(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_read_classification

    Charged reads only create fresh direct origins. Reading already
    registered log entries preserves their origin and pull classification. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_classification itsr_reads itsr_registers
  itsr_entries itsr_charged completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table
  itsr_classification itsr_reads itsr_registers itsr_entries itsr_charged.
#[local] Open Scope package_scope.

Module itsr_read_classification.
Section ReadClassification.
Context (F : khf).

Lemma read_value_classified frozen s x :
  completed_preserves (heap_classified F) (read_value F frozen s x).
Proof.
move=> h hc out hout.
apply: (heap_classified_transfer F h out.2 _ _ _ hc).
- exact: (read_value_get F frozen s x h (origins_loc F) out erefl erefl hout).
- exact: (read_value_get F frozen s x h pulls_loc out erefl erefl hout).
- exact: (read_value_get F frozen s x h (itsr_log_loc F) out erefl erefl hout).
Qed.

Lemma register_direct_classified i x h : heap_classified F h ->
  (forall z, getm (get_heap h (origins_loc F)) z != Some (direct_slot i)) ->
  forall out, out \in dinsupp (completed_run (register F (direct_slot i) x) h) ->
    heap_classified F out.2.
Proof.
move=> hc hf out; rewrite register_run.
case hx : (getm (get_heap h (origins_loc F)) x) => [s|].
- by move=> /in_dunit ->.
- move=> /in_dunit -> /=.
  rewrite /heap_classified get_set_heap_eq !get_set_heap_neq //.
  apply: (classified_fresh_direct F _ _ _ x i hc hx).
  exact: (classified_direct_unassigned F _ _ _ i hc hf).
Qed.

Lemma read_direct_classified frozen i x h : heap_classified F h ->
  (forall z, getm (get_heap h (origins_loc F)) z != Some (direct_slot i)) ->
  forall out, out \in dinsupp
    (completed_run (itsr_trace.read_hash F frozen (direct_slot i) x) h) ->
    heap_classified F out.2.
Proof.
move=> hc hf out; rewrite /itsr_trace.read_hash completed_run_bind.
move=> /dinsupp_dlet [[[s|] h1] hs hout].
- have hc1 := register_direct_classified i x h hc hf (Some s, h1) hs.
  apply: (read_value_classified frozen s x h1 hc1 out).
  by rewrite in_dinsupp.
- have hc1 := register_direct_classified i x h hc hf (None, h1) hs.
  move: hout; rewrite -in_dinsupp => /in_dunit ->; exact hc1.
Qed.

Lemma charged_classified frozen p q x h : heap_classified F h ->
  origins_bounded F p (get_heap h count_loc) (get_heap h (origins_loc F)) ->
  forall out, out \in dinsupp (completed_run (charged_read F frozen q x) h) ->
    heap_classified F out.2.
Proof.
move=> hc hb out; rewrite charged_read_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
apply: read_direct_classified.
- exact: heap_classified_put hc.
- move=> z; rewrite get_set_heap_neq //.
  apply: (origins_fresh F p (get_heap h count_loc) _ _ hb).
  by rewrite /slots_before /direct_slot /= ltnn.
Qed.

Context (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Lemma entries_registered_origins frozen log h :
  (forall x, x \in log -> getm (get_heap h (origins_loc F)) x != None) ->
  forall out, out \in dinsupp
    (completed_run (itsr_trace.read_entries F E parse frozen log) h) ->
    get_heap out.2 (origins_loc F) = get_heap h (origins_loc F).
Proof.
elim: log h => [|x log ih] h hr out; first by move=> /in_dunit ->.
have hx := hr x (mem_head x log).
case ho : (getm (get_heap h (origins_loc F)) x) => [s|] in hx; last by [].
cbn [itsr_trace.read_entries].
rewrite completed_run_bind (read_hash_registered F frozen _ x h s ho).
move=> /dinsupp_dlet [[[y|] h1] hy hout].
- have he1 := read_value_get F frozen s x h (origins_loc F)
    (Some y, h1) erefl erefl hy.
  have hr1 : forall z, z \in log -> getm (get_heap h1 (origins_loc F)) z != None.
  { move=> z hz; rewrite he1; apply: hr; by rewrite inE hz orbT. }
  move: hout; rewrite -in_dinsupp completed_run_bind
    => /dinsupp_dlet [[[entries|] h2] he hout].
  + have he2 := ih h1 hr1 (Some entries, h2) he.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    by rewrite he2 he1.
  + have he2 := ih h1 hr1 (None, h2) he.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    by rewrite he2 he1.
- have he1 := read_value_get F frozen s x h (origins_loc F)
    (None, h1) erefl erefl hy.
  move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
  exact he1.
Qed.

Lemma entries_classified frozen log h : heap_classified F h ->
  (forall x, x \in log -> getm (get_heap h (origins_loc F)) x != None) ->
  forall out, out \in dinsupp
    (completed_run (itsr_trace.read_entries F E parse frozen log) h) ->
    heap_classified F out.2.
Proof.
move=> hc hr out hout.
apply: (heap_classified_transfer F h out.2 _ _ _ hc).
- exact: (entries_registered_origins frozen log h hr out hout).
- exact: (entries_get F E parse frozen log h pulls_loc out erefl erefl erefl hout).
- exact: (entries_get F E parse frozen log h (itsr_log_loc F) out
    erefl erefl erefl hout).
Qed.

End ReadClassification.
End itsr_read_classification.
