(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_grind

    A hit on the committed digits is a strong grinding collision even
    for the same message digest. Both counters have exact two-byte
    representations and the encoded input determines the digest. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra
  chain.pre_loops chain.pre_terminal.
From Shrincs.internal.ssprove.suf.grind Require Import experiment instances.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.chain_pre.reduction leaf.chain_pre.sampling leaf.chain_pre.hop
  leaf.grind.state leaf.grind.reduction leaf.grind.sampling leaf.grind.hop
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_inner sf_reductions.
From Shrincs.internal.ssprove.rom Require Import grind_encoding.
From Stdlib Require Import BinInt ZArith.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Import stcrp_option.

Lemma sf_encoded_fresh a md mw c :
  c < 2 ^ 16 -> sf_new_input (Some c) md mw ->
  wots_c_grind_enc (shrincs_fxmss_grind_tweak a) mw.1 (sig_ctr mw.2) !=
    wots_c_grind_enc (shrincs_fxmss_grind_tweak a) md c.
Proof.
  move=> hc.
  rewrite /sf_new_input.
  apply: contra => /eqP he.
  have ht := shrincs_fxmss_grind_tweak_class a.
  have [_ hm] := grinding_encoding_slice_inj _ _ _ _ _ _ ht ht he.
  rewrite hm in he *.
  have hm' : grinding_message md (uint U16 (sig_ctr mw.2)) =
      grinding_message md (uint U16 c) := congr1 snd he.
  rewrite /grinding_message in hm'.
  have hb := congr1 (drop 4) (congr1 (drop 20) hm').
  rewrite !drop_size_cat ?size_tuple // in hb.
  have h := congr1 (int_from_bytes U16) hb.
  rewrite !int_from_to_bytes_2 /sig_ctr uint_to_nat in h.
  by rewrite eqxx /sig_ctr h to_nat_uint16 // eqxx.
Qed.

Local Opaque Th.

Lemma sf_grind_collision sp pp a md entry mw c :
  entry.2 = known_message_find shrincs_fxmss_sha256 sp pp a md -> entry.2 = Some c ->
  sf_verdict sf_new_input 0 sp pp a md entry mw -> r_grind_hit sp pp a md entry mw ->
  (wots_c_grind_enc (shrincs_fxmss_grind_tweak a) mw.1 (sig_ctr mw.2) !=
    wots_c_grind_enc (shrincs_fxmss_grind_tweak a) md c) &&
    (Th pp (wots_c_grind_enc (shrincs_fxmss_grind_tweak a) md c).1
       (wots_c_grind_enc (shrincs_fxmss_grind_tweak a) md c).2 ==
     Th pp (wots_c_grind_enc (shrincs_fxmss_grind_tweak a) mw.1
         (wcp_sig_decode
           (shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2)) mw.2).2).1
       (wots_c_grind_enc (shrincs_fxmss_grind_tweak a) mw.1
         (wcp_sig_decode
           (shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2)) mw.2).2).2).
Proof.
  move=> he hc.
  rewrite (sf_verdict_before_chain sf_new_input 0 sp pp a md entry mw isT).
  cbv zeta.
  rewrite hc eqxx ltn0Sn !andbT.
  move=> /andP[_ hf].
  rewrite /r_grind_hit hc /known_message_digits -he hc /=.
  move=> /eqP hd.
  apply/andP; split.
  - apply: sf_encoded_fresh hf.
    have hfnd : find_counter (sf_W sp a) pp md = Some c by rewrite -hc he.
    exact: (find_counter_lt (sf_W sp a) pp md c hfnd).
  - apply/eqP.
    symmetry.
    apply: (wcp_digits_inj
      (shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2))).
    exact: hd.
Qed.

Lemma sf_grind_verdict_ideal gate sp pp a md entry mw :
  (if sf_verdict gate 0 sp pp a md entry mw && r_grind_hit sp pp a md entry mw
   then false else sf_verdict gate 0 sp pp a md entry mw) =
  sf_verdict gate 1 sp pp a md entry mw.
Proof.
  rewrite (sf_verdict_before_chain gate 0 sp pp a md entry mw isT)
    (sf_verdict_before_chain gate 1 sp pp a md entry mw isT) /r_grind_hit.
  cbv zeta.
  set v := shrincs_wots_verify _ _ _ _ _ && _.
  set hit := isSome _ && _.
  by case: v; case: hit.
Qed.

Lemma sf_grind_resolve p b j m c :
  resolve (fxmss_grind_strong_game p b)
    (SCHECK, ('nat × (bytes 32 × 'nat), 'bool)) (j, (m, c)) =
  (revealed ← get stcr_option_rev_loc ;;
   #assert revealed ;;
   pp ← getSome (stcr_option_pp_loc shrincs_thf) ;;
   if b then
     tgts ← get (stcr_option_tgts_loc shrincs_thf (bytes 32)) ;;
     match getm tgts j with
     | Some (t0, (m0, c0)) =>
       let target := wots_c_grind_enc t0 m0 c0 in
       let candidate := wots_c_grind_enc t0 m c in
       ret (if wots_c_grind_class target.1 && wots_c_grind_class candidate.1
         then (candidate != target) && (Th pp target.1 target.2 ==
           Th pp candidate.1 candidate.2) else false)
     | None => ret false
     end
   else ret false).
Proof.
  by rewrite /fxmss_grind_strong_game /stcrp_option_strong.STCRP_option_strong_game
    /resolve /= coerce_kleisliE.
Qed.
