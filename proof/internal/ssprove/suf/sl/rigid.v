(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.rigid

    Use the original tree targets for both the classifier and the path
    checks. In the FORS branch the five tests together force the exact
    model serialization for the candidate randomizer. *)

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
From Shrincs.internal.ssprove.slh Require Import fors.branch fors.totality fors.real_split
  fors.branch_accept fors.coverage fors.filtered_pr sampling.hop_perfect.
From Shrincs.internal.ssprove.suf.sl Require Import provenance binding path chain xmss tower fors.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_scan_tower (one : slh_layer_scan) : slh_comparisons :=
  fun keys pk cm sg =>
    if slh_fors_parse pk cm sg is Some (a,idx,fs) then
      slh_tower_scan one pk keys 0 (a.1.2 * 2 ^ slh_xmss_height + a.2)
        (shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a idx fs)
        (slh_decode_ht sg)
    else [::].

Definition slh_scan_trees : slh_comparisons :=
  fun keys pk cm sg =>
    if slh_fors_parse pk cm sg is Some (a,idx,fs) then
      slh_fors_cands pk.1 keys a idx fs ++ slh_scan_tower slh_layer_path keys pk cm sg
    else [::].

Definition slh_add_binding (hop : slh_tcr_hop) (scan : slh_comparisons) :
    slh_tcr_hop := {|
  hop_cls := hop_cls hop;
  hop_p := hop_p hop;
  hop_pin := hop_pin hop;
  hop_calls := hop_calls hop;
  hop_univ := hop_univ hop;
  hop_wit := fun keys pk cm sg =>
    if hop_wit hop keys pk cm sg is Some w then Some w
    else hop_wit (slh_binding_hop hop scan) keys pk cm sg |}.

Lemma slh_add_binding_ok hop scan :
  slh_tcr_hop_ok hop -> slh_tcr_hop_ok (slh_add_binding hop scan).
Proof.
  move=> hok.
  have [hu hk hp hf hb hw] := hok.
  split; [exact hu | exact hk | exact hp | exact hf | exact hb |].
  move=> keys pk cm sg j m hr hv he.
  cbn [slh_add_binding hop_wit].
  case h: (hop_wit hop keys pk cm sg) => [w|].
  - by move=> e; apply: hw hr hv he _; rewrite h.
  - exact: (hop_wit_ok _ (slh_binding_hop_ok hop scan hok) keys pk cm sg j m hr hv he).
Qed.

Definition slh_strong_tree := slh_add_binding slh_tree_hop slh_scan_trees.
Definition slh_strong_chain := slh_binding_chain_hop (slh_scan_tower slh_layer_chains).

Lemma slh_strong_tree_ok : slh_tcr_hop_ok slh_strong_tree.
Proof. exact: slh_add_binding_ok slh_tree_hop_ok. Qed.

Lemma slh_strong_chain_ok : slh_tcr_hop_ok slh_strong_chain.
Proof. exact: slh_binding_chain_ok. Qed.

Local Opaque slh_tree_targets slh_binding_chain_targets slh_fors_cands slh_tower_scan
  shrincs_slh_fors_recover shrincs_slh_fors_public shrincs_slh_ht_case
  shrincs_slh_hypertree_recover shrincs_slh_hypertree_sign
  shrincs_slh_xmss_node slh_binding_wit.

Lemma slh_strong_tree_none keys pk cm sg :
  hop_wit slh_strong_tree keys pk cm sg = None ->
  slh_tree_wit keys pk cm sg = None /\
  slh_binding_wit pk (slh_tree_targets pk.1 keys) (slh_scan_trees keys pk cm sg) = None.
Proof.
  move=> h.
  cbn [slh_strong_tree slh_add_binding slh_binding_hop slh_tree_hop hop_wit] in h.
  rewrite slh_tree_hop_targets in h.
  by case: (slh_tree_wit keys pk cm sg) h.
Qed.

Local Opaque slh_dsa_digest_message shrincs_slh_decode_fors shrincs_slh_decode_hypertree
  shrincs_slh_sha256_fors_indices slh_model_root slh_model_sign.

Lemma slh_parsed_tower keys pk cm sg a idx fs :
  slh_fors_parse pk cm sg = Some (a,idx,fs) ->
  pk.2 = slh_model_root pk.1 keys ->
  slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
  shrincs_slh_forgery_case keys pk cm sg = None ->
  let index := a.1.2 * 2 ^ slh_xmss_height + a.2 in
  let node := shrincs_slh_fors_recover shrincs_slh_sha256 pk.1 a idx fs in
  shrincs_slh_hypertree_recover shrincs_slh_table pk.1 index node (slh_decode_ht sg) =
    shrincs_slh_xmss_node shrincs_slh_table pk.1 keys (4,0,0) slh_xmss_height 0 /\
  @shrincs_slh_ht_case shrincs_slh_table pk.1 keys
    (shrincs_slh_fors_public shrincs_slh_table pk.1 keys a)
    0 index node (slh_decode_ht sg) = None.
Proof.
  rewrite -slh_model_verify_literal /slh_model_verify /slh_fors_parse
    /shrincs_slh_forgery_case.
  case: (size cm.1 <= 255) => //.
  cbv zeta.
  case: ((size sg == SPHX_SIGNATURE_SIZE) && _); last discriminate.
  case: (slh_dsa_digest_message _ _ _ _) => [[digest tree] leaf].
  move=> [<- <- <-] hr /eqP hv hn.
  split; last exact hn.
  exact: etrans (shrincs_slh_table_recover_eq _ _ _ _) (etrans hv hr).
Qed.

Lemma slh_strong_replay keys pk cm sg :
  pk.2 = slh_model_root pk.1 keys ->
  slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
  shrincs_slh_forgery_case keys pk cm sg = None ->
  slh_fors_roots_wit keys pk cm sg = None ->
  slh_fors_leaf_wit keys pk cm sg = None ->
  hop_wit slh_strong_tree keys pk cm sg = None ->
  hop_wit slh_strong_chain keys pk cm sg = None ->
  sg = slh_model_sign keys pk cm (slice sg 0 16).
Proof.
  move=> hr hv hn hroots hleaf ht hc.
  have [a [idx [fs [hp he]]]] := slh_forgery_case_none keys pk cm sg hr hv hn.
  have [_ hb] := slh_strong_tree_none _ _ _ _ ht.
  cbn [slh_strong_chain slh_binding_chain_hop hop_wit] in hc.
  have [hl [htr hlf]] := slh_fors_parse_range _ _ _ _ _ _ hp.
  have hi := shrincs_slh_index_bound htr hlf.
  have [hrec hcase] := slh_parsed_tower keys pk cm sg a idx fs hp hr hv hn.
  rewrite /slh_scan_trees /slh_scan_tower hp in hb.
  rewrite /slh_scan_tower hp in hc.
  refine (slh_parse_replay keys pk cm sg a idx fs hp _ _).
  - apply: slh_fors_exact hp he hroots hleaf hb _.
    by move=> e hin; rewrite mem_cat hin.
  - have h := slh_hypertree_exact pk keys
      (shrincs_slh_fors_public shrincs_slh_table pk.1 keys a)
      _ _ _ _ _ hi hrec hcase hb hc.
    rewrite -he.
    apply: h; last by move=> e.
    by move=> e hin; rewrite mem_cat hin orbT.
Qed.
