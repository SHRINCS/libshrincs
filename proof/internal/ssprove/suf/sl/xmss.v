(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.xmss

    A layer with the honest root and no message forgery has exactly
    its honest signature, provided neither the chain walk nor the
    authentication path gives a target collision. *)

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
From Shrincs.internal.ssprove.suf.sl Require Import binding path chain.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_layer_scan : Type :=
  slh_public_key -> shrincs_slh_secret_table -> shrincs_slh_coord ->
    bytes 16 -> shrincs_slh_xmss_signature shrincs_slh_table -> seq slh_comparison.

Definition slh_layer_chains : slh_layer_scan :=
  fun pk keys a m c => slh_chain_comparisons pk keys a m c.1.

Definition slh_layer_path : slh_layer_scan :=
  fun pk keys a m c =>
    let fl := shrincs_slh_wots_recover shrincs_slh_table pk.1 a m c.1 in
    [seq slh_path_compare pk (shrincs_slh_xmss_leaf shrincs_slh_table pk.1 keys a)
      (shrincs_slh_xmss_address a) a.2 c.2 fl j | j <- iota 0 slh_xmss_height].

Local Opaque slh_binding_chain_targets slh_tree_targets shrincs_slh_sha256_hash.

Lemma slh_xmss_path_exact (pk : slh_public_key) keys l t k m c calls :
  slh_coord_ok l t k ->
  slh_binding_wit pk (slh_tree_targets pk.1 keys) calls = None ->
  let a := (l,t,k) in
  {subset slh_layer_path pk keys a m c <= calls} ->
  shrincs_slh_xmss_recover shrincs_slh_table pk.1 a m c =
    shrincs_slh_xmss_node shrincs_slh_table pk.1 keys a slh_xmss_height 0 ->
  shrincs_slh_wots_recover shrincs_slh_table pk.1 a m c.1 =
    shrincs_slh_xmss_leaf shrincs_slh_table pk.1 keys a k /\
  c.2 = shrincs_slh_xmss_auth shrincs_slh_table pk.1 keys a.
Proof.
  move=> /and3P [hl ht hk] hn a hc he.
  pose fl := shrincs_slh_wots_recover shrincs_slh_table pk.1 a m c.1.
  pose lf := shrincs_slh_xmss_leaf shrincs_slh_table pk.1 keys a.
  pose addr := shrincs_slh_xmss_address a.
  have hp := slh_path_bound pk lf addr k c.2 fl slh_xmss_height
    (slh_tree_targets pk.1 keys) calls (size_tuple _) hn.
  suff h : fl = lf k /\ tval c.2 =
      shrincs_slh_auth lf (slh_path_hash pk addr) slh_xmss_height k.
  { split; first exact (proj1 h). apply: val_inj. exact (proj2 h). }
  apply: hp.
  - move=> j hj. apply: hc. rewrite /slh_layer_path.
    apply/mapP; exists j; last by [].
    by rewrite mem_iota leq0n add0n hj.
  - move=> j hj p.
    split; first by [].
    split.
    + rewrite slh_tree_targets_eq mem_cat. apply/orP; left.
      have hq : p %/ 2 ^ (slh_xmss_height - j.+1) = 0.
      { by rewrite /p -divnMA -expnD subnKC // divn_small. }
      exact: slh_xmss_inner_in pk.1 keys l t k j.+1 p hl ht
        (introT andP (conj (ltn0Sn j) hj)) hq.
    + move=> x y x' y'.
      exact: slh_cat_tval_inj.
  - rewrite (divn_small hk). exact he.
Qed.

Lemma slh_layer_exact (pk : slh_public_key) keys l t k M m c ct cc :
  slh_coord_ok l t k ->
  slh_binding_wit pk (slh_tree_targets pk.1 keys) ct = None ->
  slh_binding_wit pk (slh_binding_chain_targets pk.1 keys) cc = None ->
  let a := (l,t,k) in
  {subset slh_layer_path pk keys a m c <= ct} ->
  {subset slh_layer_chains pk keys a m c <= cc} ->
  shrincs_slh_xmss_recover shrincs_slh_table pk.1 a m c =
    shrincs_slh_xmss_node shrincs_slh_table pk.1 keys a slh_xmss_height 0 ->
  @shrincs_slh_layer_case shrincs_slh_table pk.1 keys l t k M m c = None ->
  c = shrincs_slh_xmss_sign shrincs_slh_table pk.1 keys a m.
Proof.
  move=> ha ht hh a hp hc hr hn.
  have [hl hs] := slh_xmss_path_exact pk keys l t k m c ct ha ht hp hr.
  have he : @shrincs_slh_wots_ends_of_sig shrincs_slh_table pk.1 a m c.1 =
      @shrincs_slh_wots_ends shrincs_slh_table pk.1 a
        (shrincs_slh_wots_secrets shrincs_slh_table pk.1 keys a).
  { rewrite /shrincs_slh_layer_case -/a hl eqxx in hn.
    apply/eqP. apply: contraT => h.
    by rewrite h in hn. }
  have hw := slh_wots_bytes pk keys l t k m c.1 cc ha hh hc he.
  by rewrite (surjective_pairing c) hw hs.
Qed.
