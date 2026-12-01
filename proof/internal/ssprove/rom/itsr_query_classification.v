(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_query_classification

    Key-only challenges preserve the fresh, pulled and repeated input
    classification, with the original full message retained in each input. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_query_update itsr_classification itsr_queries
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table
  itsr_query_update itsr_classification itsr_queries.
#[local] Open Scope package_scope.

Module itsr_query_classification.
Section QueryClassification.
Context (F : khf).

Lemma query_update_origins j k m h :
  get_heap (query_update F j k m h) (origins_loc F) =
  if getm (get_heap h (origins_loc F)) (k, m) is Some _ then
    get_heap h (origins_loc F)
  else setm (get_heap h (origins_loc F)) (k, m) (challenge_slot j).
Proof.
rewrite /query_update get_set_heap_neq // pulled_heap_get //
  /registered_heap get_set_heap_neq //.
case: getm => [s|]; first by rewrite get_set_heap_neq.
by rewrite get_set_heap_eq.
Qed.

Lemma query_update_log j k m h :
  get_heap (query_update F j k m h) (itsr_log_loc F) =
    rcons (get_heap h (itsr_log_loc F)) (k, m).
Proof.
by rewrite /query_update get_set_heap_eq pulled_heap_get //
  registered_heap_get // get_set_heap_neq.
Qed.

Lemma query_update_classified j k m h :
  origin_unique F (get_heap h (origins_loc F)) -> heap_classified F h ->
  heap_classified F (query_update F j k m h).
Proof.
move=> hu hc; rewrite /heap_classified query_update_origins query_update_pulls
  query_update_log.
case hx : (getm (get_heap h (origins_loc F)) (k, m)) => [s|] /=.
- exact: (classified_existing_query F _ _ _ (k, m) s j hu hc hx).
- rewrite /pull_update /challenge_slot /=.
  exact: classified_fresh_challenge hc hx.
Qed.

Lemma query_classified (hk : LosslessCode (kh_dK F)) p m h :
  origin_unique F (get_heap h (origins_loc F)) -> heap_classified F h ->
  forall out, out \in dinsupp (completed_run (query_body F p m) h) ->
    heap_classified F out.2.
Proof.
move=> hu hc out; rewrite (query_run F hk).
case: (~~ get_heap h itsr_done_loc && (get_heap h itsr_count_loc < p)%nat).
- move=> /dinsupp_dlet [k hk' hout].
  move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: query_update_classified hu hc.
- by move=> /in_dunit ->.
Qed.

End QueryClassification.
End itsr_query_classification.
