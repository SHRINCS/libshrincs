(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.fors

    Bind both the FORS secrets and the authentication bytes. The EU
    leaf argument only needs the recovered leaf images. Here absence of
    a leaf collision also forces the corresponding preimages to agree. *)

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
From Shrincs.internal.ssprove.suf.sl Require Import binding path.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_tree_targets slh_fors_instance_count
  shrincs_slh_sha256_hash.

Lemma slh_fors_secret_exact keys pk cm sg a idx fs jj :
  slh_fors_parse pk cm sg = Some (a,idx,fs) ->
  slh_fors_leaf_wit keys pk cm sg = None ->
  let index := shrincs_slh_fors_index idx jj in
  shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a 0 index)
    [:: (tnth fs jj).1] =
  shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys a index ->
  (tnth fs jj).1 = slh_fors_secret keys a index.
Proof.
  move=> hp.
  rewrite /slh_fors_leaf_wit hp.
  case: pickP => [j h|hn] // _ he.
  have h := hn jj.
  by rewrite he eqxx andbT in h; move/negbT: h; rewrite negbK => /eqP.
Qed.

Lemma slh_fors_path_exact keys pk a idx fs (jj : 'I_slh_fors_count) calls :
  a.1.1 = 0 -> a.1.2 < 2 ^ 36 -> a.2 < 2 ^ slh_xmss_height ->
  tnth (slh_fors_recovered_roots shrincs_slh_table pk.1 a idx fs) jj =
    tnth (slh_fors_honest_roots shrincs_slh_table pk.1 keys a) jj ->
  slh_binding_wit pk (slh_tree_targets pk.1 keys) calls = None ->
  {subset slh_fors_cands pk.1 keys a idx fs <= calls} ->
  let index := shrincs_slh_fors_index idx jj in
  shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a 0 index)
    [:: (tnth fs jj).1] =
      shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys a index /\
  (tnth fs jj).2 = shrincs_slh_fors_auth shrincs_slh_table pk.1 keys a index.
Proof.
  move=> hl ht hk he hn hc index.
  pose fl := shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a 0 index)
    [:: (tnth fs jj).1].
  pose lf := shrincs_slh_fors_leaf shrincs_slh_table pk.1 keys a.
  pose addr := shrincs_slh_fors_address a.
  have hp := slh_path_bound pk lf addr index (tnth fs jj).2 fl
    slh_fors_height (slh_tree_targets pk.1 keys) calls (size_tuple _) hn.
  have hroot : shrincs_slh_path_value (slh_path_hash pk addr) index
      (tnth fs jj).2 fl slh_fors_height =
      shrincs_slh_node lf (slh_path_hash pk addr) slh_fors_height
        (index %/ 2 ^ slh_fors_height).
  { rewrite /index shrincs_slh_fors_index_root.
    rewrite !tnth_mktuple in he.
    exact he. }
  suff h : fl = lf index /\
      (tval (tnth fs jj).2) = shrincs_slh_auth lf (slh_path_hash pk addr) slh_fors_height index.
  { split; first exact (proj1 h). apply: val_inj. exact (proj2 h). }
  apply: hp _ _ hroot.
  - move=> j hj.
    apply: hc. rewrite /slh_fors_cands.
    apply/flatten_mapP; exists jj; first by rewrite mem_enum.
    apply/mapP; exists j; last by [].
    by rewrite mem_iota add0n leq0n hj.
  - move=> j hj p.
    split; first exact: slh_fors_tag.
    split.
    + have hq : p %/ 2 ^ (slh_fors_height - j.+1) < slh_fors_count.
      { rewrite /p -divnMA -expnD subnKC // /index.
        by rewrite shrincs_slh_fors_index_root. }
      exact: slh_fors_inner_in pk.1 keys a j p hl ht hk hj hq.
    + move=> l r l' r'. exact: slh_fors_message_inj (ltn0Sn j).
Qed.

Lemma slh_fors_exact keys pk cm sg a idx fs calls :
  slh_fors_parse pk cm sg = Some (a,idx,fs) ->
  shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a idx fs =
    shrincs_slh_fors_public shrincs_slh_table pk.1 keys a ->
  slh_fors_roots_wit keys pk cm sg = None ->
  slh_fors_leaf_wit keys pk cm sg = None ->
  slh_binding_wit pk (slh_tree_targets pk.1 keys) calls = None ->
  {subset slh_fors_cands pk.1 keys a idx fs <= calls} ->
  fs = shrincs_slh_fors_sign shrincs_slh_table pk.1 keys a idx.
Proof.
  move=> hp hrec hr hl hn hc.
  have [ha [ht hk]] := slh_fors_parse_range _ _ _ _ _ _ hp.
  have he := slh_roots_honest keys pk cm sg a idx fs hp hrec hr.
  apply: eq_from_tnth => jj.
  have [hi hs] := slh_fors_path_exact keys pk a idx fs jj calls ha ht hk
    (congr1 (fun t => tnth t jj) he) hn hc.
  have hsec := slh_fors_secret_exact keys pk cm sg a idx fs jj hp hl hi.
  rewrite /shrincs_slh_fors_sign tnth_mktuple.
  by rewrite (surjective_pairing (tnth fs jj)) hsec hs.
Qed.
