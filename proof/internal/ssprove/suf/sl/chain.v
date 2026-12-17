(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.chain

    Compare the suffix of each chain with its honest values at the
    same positions. Equal ends force the actual starting bytes to agree
    when the digit is unchanged and no binding witness exists. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.lib Require Import chain.core.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.digest bridge.digits bridge.model bridge.table bridge.verify
  wots.classes wots.schedule wots.universe wots.chain_hop wots.pk_hop
  hypertree.layer hypertree.classify hypertree.forgery hypertree.merkle_extract
  fors.parse fors.nodes fors.classes fors.roots fors.leaf_hop fors.universe
  fors.roots_hop fors.tree fors.tree_hop fors.tree_wit fors.tree_hop_ok
  fors.tree_mem fors.accept_honest sampling.hop sampling.th_form
  sampling.tcr_service sampling.kprog.
From Shrincs.internal.ssprove.suf.sl Require Import binding.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_chain_compare (pk : slh_public_key) keys a i d x j : slh_comparison :=
  (shrincs_slh_wots_hash_address a i (d+j),
   [:: shrincs_slh_chain shrincs_slh_table pk.1 a i x d j],
   [:: shrincs_slh_chain shrincs_slh_table pk.1 a i (wots_secret keys a i) 0 (d+j)]).

Definition slh_chain_comparisons (pk : slh_public_key) keys a m
    (sg : shrincs_slh_wots_signature shrincs_slh_table) :=
  flatten [seq let d := tnth (slh_encode shrincs_slh_table m) i in
    [seq slh_chain_compare pk keys a i d (tnth sg i) j
      | j <- iota 0 (slh_chain_base.-1 - d)] | i <- enum 'I_slh_chain_count].

Local Opaque slh_binding_chain_targets shrincs_slh_sha256_hash.

Lemma slh_chain_last pp a i x d n :
  d + n < slh_chain_base ->
  shrincs_slh_chain shrincs_slh_table pp a i x d n.+1 =
  shrincs_slh_sha256_hash pp (shrincs_slh_wots_hash_address a i (d+n))
    [:: shrincs_slh_chain shrincs_slh_table pp a i x d n].
Proof. by move=> h; rewrite /shrincs_slh_chain chainc_rcons FcE. Qed.

Lemma slh_chain_exact (pk : slh_public_key) keys l t k i d x calls n :
  slh_coord_ok l t k -> i < slh_chain_count ->
  slh_binding_wit pk (slh_binding_chain_targets pk.1 keys) calls = None ->
  let a := (l,t,k) in
  d + n <= slh_chain_base.-1 ->
  (forall j, j < n -> slh_chain_compare pk keys a i d x j \in calls) ->
  shrincs_slh_chain shrincs_slh_table pk.1 a i x d n =
    shrincs_slh_chain shrincs_slh_table pk.1 a i (wots_secret keys a i) 0 (d+n) ->
  x = shrincs_slh_chain shrincs_slh_table pk.1 a i (wots_secret keys a i) 0 d.
Proof.
  move=> ha hi hn a.
  elim: n => [|n ih] hpos hc he; first by rewrite addn0 in he.
  rewrite addnS in hpos he.
  have hj : d+n < slh_chain_base.-1 := hpos.
  have hj' := ltnW hj.
  have hw : d+n < slh_chain_base := leq_trans hj (leq_pred _).
  rewrite slh_chain_last // (slh_chain_last _ _ _ _ 0) ?add0n // in he.
  apply: ih hj' _ _.
  - move=> j h. exact: hc (ltn_trans h (ltnSn n)).
  - have hcall := hc n (ltnSn n).
    have hm := slh_binding_chain_mem pk.1 keys l t k i (d+n) ha hi hj.
    have hi' := slh_binding_none _ _ _ _ _ _ hn hcall erefl hm he.
    exact: val_inj hi'.
Qed.

Lemma slh_wots_bytes (pk : slh_public_key) keys l t k m sg calls :
  slh_coord_ok l t k ->
  slh_binding_wit pk (slh_binding_chain_targets pk.1 keys) calls = None ->
  let a := (l,t,k) in
  {subset slh_chain_comparisons pk keys a m sg <= calls} ->
  @shrincs_slh_wots_ends_of_sig shrincs_slh_table pk.1 a m sg =
    @shrincs_slh_wots_ends shrincs_slh_table pk.1 a
      (shrincs_slh_wots_secrets shrincs_slh_table pk.1 keys a) ->
  sg = shrincs_slh_wots_sign shrincs_slh_table pk.1 a m
    (shrincs_slh_wots_secrets shrincs_slh_table pk.1 keys a).
Proof.
  move=> ha hn a hc he.
  apply: eq_from_tnth => i.
  have hi := congr1 (fun t => tnth t i) he.
  rewrite /shrincs_slh_wots_ends_of_sig /shrincs_slh_wots_ends
    tnth_mktuple tnth_mktuple /shrincs_slh_wots_secrets tnth_mktuple in hi.
  rewrite /shrincs_slh_wots_sign tnth_mktuple /shrincs_slh_wots_secrets tnth_mktuple.
  pose d := tnth (slh_encode shrincs_slh_table m) i.
  have hd : d <= slh_chain_base.-1 := ltn_ord d.
  have hchain := (slh_chain_exact pk keys l t k i d (tnth sg i) calls
    (slh_chain_base.-1 - d) ha (ltn_ord i) hn).
  cbv zeta in hchain.
  refine (hchain _ _ _).
  - by rewrite subnKC.
  - move=> j hj. apply: hc.
    rewrite /slh_chain_comparisons.
    apply/flatten_mapP; exists i; first by rewrite mem_enum.
    apply/mapP; exists j; last by [].
    by rewrite mem_iota leq0n add0n hj.
  - rewrite subnKC. exact hd. exact hi.
Qed.
