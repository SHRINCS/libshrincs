(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_input

    The first leaf test removes changed endpoints on a repeated input.
    The second leaves only new digest/counter pairs. Both tests precede
    the UD ladder. The counter and vector account for all WOTS bytes. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor
  sf_known sf_seed sf_chain.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

From Shrincs.internal.ssprove Require Import rom.itsr_fibre.
From Shrincs.internal.ssprove.suf Require Import sf_wire.
From mathcomp Require Import word_ssrZ word.
From Stdlib Require Import BinInt ZArith.
#[local] Open Scope nat_scope.

Lemma sf_counter_value (x : Bytes 2) :
  wunsigned (int_from_bytes U16 x) =
    foldl (fun acc b => acc * 256 + wunsigned b)%Z 0%Z x.
Proof.
  have hx := sf_bytes_range x.
  rewrite size_tuple in hx.
  apply: wunsigned_repr_small; exact hx.
Qed.

Lemma sf_counter_bytes (x : Bytes 2) :
  int_to_bytes (int_from_bytes U16 x) 2 = x.
Proof.
  apply: val_inj.
  apply: itsr_bytes_fold_inj; first by rewrite !size_tuple.
  by rewrite -!sf_counter_value int_from_to_bytes_2.
Qed.

Lemma sf_block_bytes (sg : seq UInt8) start n :
  flatten [seq tval v | v <- [seq slice sg (2 + k * 16) 16 | k <- iota start n]] =
    tval (slice sg (2 + start * 16) (n * 16)).
Proof.
  elim: n start => [|n ih] start; first by [].
  rewrite mulSn slice_cat.
  cbn [iota map flatten].
  by rewrite /= ih mulSn [16 + _]addnC addnA.
Qed.

Lemma sf_sig_bytes (sg : leaf_opening_signature) :
  sig_of (sig_blocks sg) (sig_ctr sg) = sg.
Proof.
  have hb : flatten [seq tval v | v <- sig_blocks sg] =
      tval (slice sg 2 WOTS_C_CHAINS_SIZE) := sf_block_bytes sg 0 WOTS_C_CHAIN_COUNT.
  rewrite /sig_of /sig_ctr hb uint_to_nat sf_counter_bytes.
  have he := slice_cat sg 0 2 WOTS_C_CHAINS_SIZE.
  by rewrite slice_all in he; rewrite -he slice_all.
Qed.

Definition sf_W (sp : shrincs_fxmss_structure) a :=
  shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2).

Definition sf_new_input (oc : option nat) (md : bytes 32)
    (mw : bytes 32 * leaf_opening_signature) :=
  ~~ ((mw.1 == md) && (oc == Some (sig_ctr mw.2))).

Definition sf_pair_gate : sf_leaf_gate :=
  fun sp pp a _ md mw =>
    sf_new_input (known_message_find shrincs_fxmss_sha256 sp pp a md) md mw.

Definition sf_ends_gate : sf_leaf_gate :=
  fun sp pp a xs md mw =>
    sf_strong_gate sp pp a xs md mw &&
      (sf_pair_gate sp pp a xs md mw ||
        (prepared_leaf_forged_ends sp pp a mw == chain_ends (sf_W sp a) pp xs)).

Definition sf_early_gate (hash b : bool) : sf_leaf_gate :=
  if hash then (if b then sf_ends_gate else sf_pair_gate)
  else (if b then sf_strong_gate else sf_ends_gate).

Lemma sf_pair_strong sp pp a xs md mw :
  sf_pair_gate sp pp a xs md mw -> sf_strong_gate sp pp a xs md mw.
Proof.
  rewrite /sf_pair_gate /sf_new_input /sf_strong_gate.
  apply: contra => /andP[hm /eqP he].
  rewrite /leaf_sign_at /shrincs_fxmss_leaf_sign /shrincs_wots_sign in he.
  pose W := sf_W sp a.
  rewrite /known_message_find.
  case ec: (find_counter W pp md) => [c|]; rewrite ec in he; last by [].
  have hc : c < 2 ^ 16 := find_counter_lt W pp md c ec.
  case: he => he.
  rewrite hm -he.
  change (Some c == Some (sig_ctr (sig_of (sign_chains W pp xs (digest_of W pp md c)) c))).
  by rewrite sig_ctr_of // eqxx.
Qed.

Lemma sf_early_weaker hash sp pp a xs md mw :
  sf_early_gate hash false sp pp a xs md mw ->
  sf_early_gate hash true sp pp a xs md mw.
Proof.
  case: hash; rewrite /sf_early_gate /sf_ends_gate.
  - by move=> hp; rewrite hp (sf_pair_strong _ _ _ _ _ _ hp).
  - by move=> /andP[].
Qed.

Lemma sf_changed_values sp pp a xs md (mw : bytes 32 * leaf_opening_signature) :
  let W := sf_W sp a in
  let sg := wcp_sig_decode W mw.2 in
  sf_strong_gate sp pp a xs md mw -> ~~ sf_pair_gate sp pp a xs md mw ->
  sg.1 != sign_chains W pp xs (digest_of W pp mw.1 sg.2).
Proof.
  move=> W sg.
  rewrite /sf_pair_gate /sf_new_input negbK /sf_strong_gate.
  move=> hn /andP[hm /eqP hc].
  apply/negP => /eqP he.
  move/negP: hn; apply.
  rewrite hm /leaf_sign_at /shrincs_fxmss_leaf_sign /shrincs_wots_sign.
  rewrite /known_message_find in hc.
  rewrite hc.
  move/eqP: hm => hm.
  rewrite -hm.
  change (Some (sig_of (sign_chains W pp xs (digest_of W pp mw.1 sg.2)) (sig_ctr mw.2)) ==
    Some mw.2).
  by rewrite -he; change (Some (sig_of (sig_blocks mw.2) (sig_ctr mw.2)) == Some mw.2);
    rewrite sf_sig_bytes eqxx.
Qed.
