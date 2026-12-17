(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.binding

    A collision test against the honest schedule at the same address.
    Unlike the EU classification, scan all supplied verification calls,
    including changed siblings and chains with unchanged digits.
    The chain schedule targets exactly the public fifteen-step class. *)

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

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_count slh_wots_keys leaves_trace shrincs_slh_sha256_hash.

Definition slh_comparison : Type :=
  (shrincs_slh_address * seq (bytes 16) * seq (bytes 16))%type.

Definition slh_comparisons : Type :=
  shrincs_slh_secret_table -> slh_public_key -> slh_message ->
    slh_signature -> seq slh_comparison.

Definition slh_binding_check (pk : slh_public_key) (targets : seq tcr_call)
    (c : slh_comparison) : option (nat * tcr_msg) :=
  let '(ad, x, y) := c in
  let e := hcall_trace ad y in
  if [&& slh_hash_tag ad, e \in targets,
         slh_th_message ad x != slh_th_message ad y &
         shrincs_slh_sha256_hash pk.1 ad x == shrincs_slh_sha256_hash pk.1 ad y]
  then Some (index e targets, slh_th_message ad x) else None.

Definition slh_binding_wit pk targets calls :=
  ohead (pmap (slh_binding_check pk targets) calls).

Lemma slh_binding_sound pk targets calls j m :
  slh_binding_wit pk targets calls = Some (j,m) ->
  exists t m0,
    [/\ qnth targets j = Some (t,m0), m != m0 & Th pk.1 t m = Th pk.1 t m0].
Proof.
  rewrite /slh_binding_wit.
  elim: calls => [|[[ad x] y] calls ih] //.
  cbn [pmap]. rewrite /slh_binding_check.
  case h: [&& _, _, _ & _]; last exact ih.
  case: (and4P h) => htag hmem hne /eqP hh [<- <-].
  set e := hcall_trace ad y in hmem *.
  have hi : index e targets < size targets by rewrite index_mem.
  have [v hv] := qnth_some _ _ hi.
  have hn := qnth_nth e _ _ v hv.
  rewrite nth_index // in hn.
  rewrite -hn in hv.
  exists (slh_th_tweak ad), (slh_th_message ad y).
  split => //.
  exact: etrans (esym (shrincs_slh_sha256_hash_Th pk.1 ad x htag))
    (etrans hh (shrincs_slh_sha256_hash_Th pk.1 ad y htag)).
Qed.

Lemma slh_binding_none pk targets calls ad x y :
  slh_binding_wit pk targets calls = None ->
  (ad,x,y) \in calls ->
  slh_hash_tag ad ->
  hcall_trace ad y \in targets ->
  shrincs_slh_sha256_hash pk.1 ad x = shrincs_slh_sha256_hash pk.1 ad y ->
  slh_th_message ad x = slh_th_message ad y.
Proof.
  move=> hn hc ht hm he.
  case hne: (slh_th_message ad x == slh_th_message ad y); first exact: eqP hne.
  have hw : slh_binding_check pk targets (ad,x,y) =
      Some (index (hcall_trace ad y) targets, slh_th_message ad x).
  { by rewrite /slh_binding_check ht hm hne he eqxx. }
  have hw' : (index (hcall_trace ad y) targets, slh_th_message ad x) \in
      pmap (slh_binding_check pk targets) calls.
  { rewrite mem_pmap. by apply/mapP; exists (ad,x,y). }
  rewrite /slh_binding_wit in hn.
  by case: (pmap _ calls) hn hw' => [|w ws].
Qed.

(** Replace only the witness, preserving the existing schedule and cap. *)
Definition slh_binding_hop (hop : slh_tcr_hop) (scan : slh_comparisons) :
    slh_tcr_hop := {|
  hop_cls := hop_cls hop;
  hop_p := hop_p hop;
  hop_pin := hop_pin hop;
  hop_calls := hop_calls hop;
  hop_univ := hop_univ hop;
  hop_wit := fun keys pk cm sg =>
    slh_binding_wit pk (hop_targets hop pk.1 keys) (scan keys pk cm sg) |}.

Lemma slh_binding_hop_ok hop scan :
  slh_tcr_hop_ok hop -> slh_tcr_hop_ok (slh_binding_hop hop scan).
Proof.
  move=> [hu hk hp hf hb _].
  split; [exact hu | exact hk | exact hp | exact hf | exact hb |].
  move=> keys pk cm sg j m _ _ _.
  exact: (slh_binding_sound pk (hop_targets hop pk.1 keys) (scan keys pk cm sg) j m).
Qed.

Definition slh_binding_chain_targets pp keys :=
  class_calls slh_wots_chain_class (leaves_trace pp keys).

Lemma slh_binding_chain_filter pp keys :
  slh_binding_chain_targets pp keys =
  [seq c <- chain_targets pp keys | has (fun p => c.1.2 == uint U32 p) (iota 0 15)].
Proof.
  rewrite /slh_binding_chain_targets /chain_targets /class_calls.
  rewrite -filter_predI.
  apply: eq_filter => c.
  by rewrite /slh_wots_chain_class /= andbC.
Qed.

Lemma slh_binding_chain_mem pp keys l t k i j :
  slh_coord_ok l t k -> i < slh_chain_count -> j < slh_chain_base.-1 ->
  hcall_trace (shrincs_slh_wots_hash_address (l,t,k) i j)
    [:: shrincs_slh_chain shrincs_slh_table pp (l,t,k) i
      (wots_secret keys (l,t,k) i) 0 j]
    \in slh_binding_chain_targets pp keys.
Proof.
  move=> /and3P [hl ht hk] hi hj.
  rewrite slh_binding_chain_filter mem_filter.
  apply/andP; split; last exact: chain_call_mem.
  apply/hasP; exists j.
  - by rewrite mem_iota add0n leq0n.
  - exact: eqxx.
Qed.

Definition slh_binding_chain_hop (scan : slh_comparisons) : slh_tcr_hop := {|
  hop_cls := slh_wots_chain_class;
  hop_p := slh_wots_count * (slh_chain_count * slh_chain_base.-1);
  hop_pin := slh_pin_tweak;
  hop_calls := leaves_trace;
  hop_univ := leaves_prog slh_wots_chain_class;
  hop_wit := fun keys pk cm sg =>
    slh_binding_wit pk (slh_binding_chain_targets pk.1 keys) (scan keys pk cm sg) |}.

Lemma slh_binding_filter_size (p : pred tcr_call) xs :
  size (filter p xs) <= size xs.
Proof. rewrite size_filter. exact: count_size. Qed.

Lemma slh_binding_chain_ok scan : slh_tcr_hop_ok (slh_binding_chain_hop scan).
Proof.
  split.
  - move=> L keys. exact: leaves_prog_valid.
  - move=> keys. exact: kprog_leaves.
  - by [].
  - move=> pp keys.
    change (uniq (unzip1 (slh_binding_chain_targets pp keys))).
    rewrite slh_binding_chain_filter.
    apply: (subseq_uniq (map_subseq fst (filter_subseq _ _))).
    exact (chain_targets_uniq pp keys).
  - move=> pp keys.
    change (size (slh_binding_chain_targets pp keys) <=
      slh_wots_count * (slh_chain_count * slh_chain_base.-1)).
    rewrite slh_binding_chain_filter -(chain_targets_size pp keys).
    rewrite /chain_targets. exact: slh_binding_filter_size.
  - move=> keys pk cm sg j m _ _ _.
    exact (slh_binding_sound pk (slh_binding_chain_targets pk.1 keys)
      (scan keys pk cm sg) j m).
Qed.
