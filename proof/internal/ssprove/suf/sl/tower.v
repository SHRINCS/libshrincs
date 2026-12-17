(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.tower

    Traverse the candidate from its recovered FORS public key. In the
    absence of a hypertree forgery, every recovered message for the next
    layer is honest. The two binding tests then fix every layer's bytes. *)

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
From Shrincs.internal.ssprove.suf.sl Require Import binding path chain xmss.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Fixpoint slh_tower_scan (one : slh_layer_scan) (pk : slh_public_key) keys
    (layer index : nat) (m : bytes 16)
    (sg : seq (shrincs_slh_xmss_signature shrincs_slh_table)) :
    seq slh_comparison :=
  if sg is c :: rest then
    let a := shrincs_slh_layer_coord layer index in
    one pk keys a m c ++
    slh_tower_scan one pk keys layer.+1 (index %/ 2 ^ slh_xmss_height)
      (shrincs_slh_xmss_recover shrincs_slh_table pk.1 a m c) rest
  else [::].

Local Opaque slh_binding_chain_targets slh_tree_targets
  shrincs_slh_xmss_recover shrincs_slh_xmss_sign shrincs_slh_xmss_node
  shrincs_slh_layer_case slh_layer_path slh_layer_chains.

Lemma slh_layer_div index n :
  (index %/ 2 ^ slh_xmss_height) %/ (2 ^ slh_xmss_height) ^ n =
  index %/ (2 ^ slh_xmss_height) ^ n.+1.
Proof. by rewrite -divnMA expnS mulnC. Qed.

Lemma slh_tower_exact (pk : slh_public_key) keys M0 ct cc sg :
  slh_binding_wit pk (slh_tree_targets pk.1 keys) ct = None ->
  slh_binding_wit pk (slh_binding_chain_targets pk.1 keys) cc = None ->
  forall layer index m,
  layer + size sg <= slh_layer_count ->
  index < 2 ^ (slh_xmss_height * (slh_layer_count - layer)) ->
  shrincs_slh_layers_recover shrincs_slh_table pk.1 layer index m sg =
    @shrincs_slh_honest_message shrincs_slh_table pk.1 keys M0
      (layer + size sg) (index %/ (2 ^ slh_xmss_height) ^ size sg) ->
  @shrincs_slh_ht_case shrincs_slh_table pk.1 keys M0 layer index m sg = None ->
  {subset slh_tower_scan slh_layer_path pk keys layer index m sg <= ct} ->
  {subset slh_tower_scan slh_layer_chains pk keys layer index m sg <= cc} ->
  sg = shrincs_slh_layers_sign shrincs_slh_table (size sg) pk.1 keys layer index m.
Proof.
  move=> ht hc.
  elim: sg => [|c rest ih] layer index m hlen hidx hr hn hp hw; first by [].
  have hl : layer < slh_layer_count.
  { by apply: leq_trans hlen; rewrite /= addnS ltnS leq_addr. }
  have [ha hi] := shrincs_slh_index_step hl hidx.
  pose a := shrincs_slh_layer_coord layer index.
  pose next := index %/ 2 ^ slh_xmss_height.
  pose m' := shrincs_slh_xmss_recover shrincs_slh_table pk.1 a m c.
  have hr' : shrincs_slh_layers_recover shrincs_slh_table pk.1 layer.+1 next m' rest =
      @shrincs_slh_honest_message shrincs_slh_table pk.1 keys M0
        (layer.+1 + size rest) (next %/ (2 ^ slh_xmss_height) ^ size rest).
  { have hj : next %/ (2 ^ slh_xmss_height) ^ size rest =
        index %/ (2 ^ slh_xmss_height) ^ (size rest).+1 :=
      slh_layer_div index (size rest).
    rewrite hj addSnnS.
    exact hr. }
  have hl' : layer.+1 + size rest <= slh_layer_count by rewrite addSnnS.
  cbn [shrincs_slh_ht_case] in hn.
  case hnone: (@shrincs_slh_ht_case shrincs_slh_table pk.1 keys M0
      layer.+1 next m' rest) => [cs|]; first by rewrite hnone in hn.
  rewrite hnone in hn.
  have hroot := @shrincs_slh_ht_case_ok shrincs_slh_table pk.1 keys
    shrincs_slh_table_antichain M0 rest layer.+1 next m' hl' hi hr'.
  rewrite hnone in hroot.
  have he : c = shrincs_slh_xmss_sign shrincs_slh_table pk.1 keys a m.
  { apply: (slh_layer_exact pk keys a.1.1 a.1.2 a.2
      (@shrincs_slh_honest_message shrincs_slh_table pk.1 keys M0 layer index)
      m c ct cc ha ht hc) => //.
    - move=> e he. apply: hp. cbn [slh_tower_scan].
      by rewrite mem_cat he.
    - move=> e he. apply: hw. cbn [slh_tower_scan].
      by rewrite mem_cat he. }
  have he' := ih layer.+1 next m' hl' hi hr' hnone.
  have hrest : rest = shrincs_slh_layers_sign shrincs_slh_table (size rest)
      pk.1 keys layer.+1 next m'.
  { apply: he'.
    - move=> e he0. apply: hp. cbn [slh_tower_scan].
      by rewrite mem_cat he0 orbT.
    - move=> e he0. apply: hw. cbn [slh_tower_scan].
      by rewrite mem_cat he0 orbT. }
  cbn [size shrincs_slh_layers_sign].
  by rewrite {1}hrest /m' he.
Qed.

Lemma slh_hypertree_exact (pk : slh_public_key) keys M0 ct cc index m
    (sg : shrincs_slh_hypertree_signature shrincs_slh_table) :
  index < 2 ^ (slh_xmss_height * slh_layer_count) ->
  shrincs_slh_hypertree_recover shrincs_slh_table pk.1 index m sg =
    shrincs_slh_xmss_node shrincs_slh_table pk.1 keys (4,0,0) slh_xmss_height 0 ->
  @shrincs_slh_ht_case shrincs_slh_table pk.1 keys M0 0 index m sg = None ->
  slh_binding_wit pk (slh_tree_targets pk.1 keys) ct = None ->
  slh_binding_wit pk (slh_binding_chain_targets pk.1 keys) cc = None ->
  {subset slh_tower_scan slh_layer_path pk keys 0 index m sg <= ct} ->
  {subset slh_tower_scan slh_layer_chains pk keys 0 index m sg <= cc} ->
  sg = shrincs_slh_hypertree_sign shrincs_slh_table pk.1 keys index m.
Proof.
  move=> hi hr hn ht hc hp hw.
  have h := slh_tower_exact pk keys M0 ct cc sg ht hc 0 index m.
  have hz : index %/ (2 ^ slh_xmss_height) ^ slh_layer_count = 0.
  { by rewrite -expnM divn_small. }
  rewrite size_tuple hz subn0 in h.
  apply: val_inj.
  exact: (h (leqnn _) hi hr hn hp hw).
Qed.
