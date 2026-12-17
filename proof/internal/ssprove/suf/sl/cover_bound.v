(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.cover_bound

    Transport pair freshness through the existing FORS simulation. Only
    supported successful returns need satisfy the extra predicate. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre.
From Shrincs.internal.ssprove.lib Require Import games.open_pre_average
  games.open_pre_events games.open_pre_defer.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes fors.sim_sign_rel fors.parse
  fors.itsr fors.sim_link model.fors model.hypertree model.signature
  hypertree.forgery bridge.digest bridge.digits bridge.verify instance
  fors.cover_hop.
From Shrincs.internal.ssprove.slh Require Import fors.sim_final sampling.filter.
From Shrincs.internal.ssprove.suf.sl Require Import router provenance cases.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.

From Shrincs.internal.ssprove.lib Require Import games.open_pre_run games.tcr_run.
From Shrincs.internal.ssprove.slh Require Import fors.sim_bound.
From Shrincs.internal.ssprove.suf.sl Require Import ladder picked.
Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Definition slh_pair_support hedged q_s (c : raw_code (slh_message × slh_signature)) :=
  forall q, q \in dinsupp (Pr_code (code_link c (slh_strong_cover hedged q_s))
    empty_heap) -> cover_event slh_strong_acc q.1 q.2 -> slh_cover_pair q.1 q.2.

Lemma slh_pair_event h0 h1 cand :
  sim_inv (h0, h1) ->
  cover_event slh_strong_acc cand h0 && boolp.asbool (slh_cover_pair cand h0) =
  [&& fors_event slh_strong_acc cand h1, boolp.asbool (fors_ready h1) &
    boolp.asbool (slh_sim_pair cand h1)].
Proof.
  move=> hi.
  have [he hr] := cover_event_fors slh_strong_acc h0 h1 cand hi.
  rewrite (slh_cover_pair_sim _ _ _ hi) he in hr *.
  case hf: (fors_event slh_strong_acc cand h1) => //=.
  by rewrite (boolp.asboolT (hr hf)).
Qed.

Lemma slh_pair_cover_le hedged q_s LA c (vc : ValidCode LA slh_prefix c) :
  fseparate LA slh_cover_locations ->
  fseparate LA (unionm sim_locations (open_pre.locations sim_T)) ->
  slh_pair_support hedged q_s c ->
  dfst (Pr_code
    (cand ← code_link c (slh_strong_cover hedged q_s) ;;
     slh_cover_check_body slh_strong_acc (fun a w => a && ~~ w) cand) empty_heap) true <=
  \P_[Pr_code (code_link c (link (slh_sim hedged q_s) (fors_open_pre true))) empty_heap]
    (fun q => exo_event sim_T shrincs_fors_dspr_encode slh_fors_ts
       (fun s _ => psi_succ sim_T shrincs_fors_dspr_encode s)
       (fors_pick q.1 q.2, q.2)).
Proof.
  move=> hd he hs.
  rewrite (run_prob_event _ _ _ empty_heap
    (fun q => cover_event slh_strong_acc q.1 q.2)
    (fun u h => cover_check_event slh_strong_acc u h)).
  have hl := sim_prefix_link slh_strong_acc hedged q_s (fun a w => a && ~~ w)
    LA _ c vc hd he.
  have ht := pr_eq_events _ _ _ _ _ _ empty_heap empty_heap
    (fun q => cover_event slh_strong_acc q.1 q.2 && boolp.asbool (slh_cover_pair q.1 q.2))
    (fun q => [&& fors_event slh_strong_acc q.1 q.2, boolp.asbool (fors_ready q.2) &
      boolp.asbool (slh_sim_pair q.1 q.2)]) hl sim_inv_empty.
  have hp : forall x y,
      (fun '(x, h0) '(y, h1) => x = y /\ sim_inv (h0, h1)) x y ->
      (fun q : slh_message * slh_signature * heap =>
        cover_event slh_strong_acc q.1 q.2 && boolp.asbool (slh_cover_pair q.1 q.2)) x =
      (fun q : slh_message * slh_signature * heap =>
        [&& fors_event slh_strong_acc q.1 q.2, boolp.asbool (fors_ready q.2) &
          boolp.asbool (slh_sim_pair q.1 q.2)]) y.
  { move=> [u h0] [v h1] [-> hi]. exact: slh_pair_event hi. }
  specialize (ht hp).
  eapply (le_trans (y := \P_[Pr_code (code_link c (slh_strong_cover hedged q_s))
    empty_heap] (fun q => cover_event slh_strong_acc q.1 q.2 &&
      boolp.asbool (slh_cover_pair q.1 q.2)))); last first.
  - rewrite ht.
    apply: subset_pr => q /and3P [hev hr hf].
    apply: (fors_success_pair slh_strong_acc _ _ _ hev).
    + move=> st log cand hroot ha.
      by have [hh _ _] := slh_strong_acc_facts _ _ _ hroot ha.
    + by move: hr; rewrite boolp.asboolE.
    + by move: hf; rewrite boolp.asboolE.
  - apply: le_in_pr => q hq hev.
    apply/andP; split => //.
    rewrite boolp.asboolE. exact: hs hq hev.
Qed.
