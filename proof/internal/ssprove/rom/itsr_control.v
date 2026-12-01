(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_control

    Control-flow rules for the slot-completion kernel. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_state itsr_slot_kernel
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel.
#[local] Open Scope package_scope.

Module itsr_control.
Section Control.
Context (F : khf).

Lemma state_invariant_put p q h (l : Location) (v : l) :
  (origins_loc F).1 != l.1 -> (tape_loc F).1 != l.1 -> (map_loc F).1 != l.1 ->
  itsr_count_loc.1 != l.1 -> count_loc.1 != l.1 -> (itsr_log_loc F).1 != l.1 ->
  state_invariant F p q h -> state_invariant F p q (set_heap h l v).
Proof.
move=> ho ht hm hc hd hl.
rewrite /state_invariant
  (get_set_heap_neq h l v itsr_count_loc hc)
  (get_set_heap_neq h l v count_loc hd)
  (table_state_put F _ _ h l v ho ht hm).
move=> [hi [hp [hq hr]]]; split; first exact hi.
split; first exact hp.
split; first exact hq.
move=> x; rewrite /log_registered
  (get_set_heap_neq h l v (itsr_log_loc F) hl)
  (get_set_heap_neq h l v (origins_loc F) ho).
exact: hr.
Qed.

Lemma slot_kernel_get js (l : Location) (A : choiceType)
    (k0 k1 : l -> raw_code A) h :
  l.1 != (tape_loc F).1 ->
  (\dlet_(s <- complete_heap F js h) completed_run (k0 (get_heap h l)) s) =
  lift_heap (complete_heap F js) (completed_run (k1 (get_heap h l)) h) ->
  (\dlet_(s <- complete_heap F js h) completed_run (x ← get l ;; k0 x) s) =
  lift_heap (complete_heap F js) (completed_run (x ← get l ;; k1 x) h).
Proof.
move=> hl hk; cbn [completed_run].
transitivity (\dlet_(s <- complete_heap F js h) completed_run (k0 (get_heap h l)) s).
- apply: distr_ext => z; apply: eq_in_dlet => // s hs z'.
  by rewrite (complete_heap_get F js h l hl s hs).
- exact hk.
Qed.

Lemma slot_kernel_put js (l : Location) (v : l) (A : choiceType)
    (c0 c1 : raw_code A) h :
  l.1 != (tape_loc F).1 ->
  (\dlet_(s <- complete_heap F js (set_heap h l v)) completed_run c0 s) =
  lift_heap (complete_heap F js) (completed_run c1 (set_heap h l v)) ->
  (\dlet_(s <- complete_heap F js h) completed_run (#put l := v ;; c0) s) =
  lift_heap (complete_heap F js) (completed_run (#put l := v ;; c1) h).
Proof.
move=> hl hc; cbn [completed_run].
by rewrite -(dlet_dmargin_ext (fun s => set_heap s l v))
  -(complete_heap_put F js h l v hl).
Qed.

Lemma slot_kernel_assert js (A : choice_type) (b : bool) (c0 c1 : raw_code A) h :
  (b -> (\dlet_(s <- complete_heap F js h) completed_run c0 s) =
    lift_heap (complete_heap F js) (completed_run c1 h)) ->
  (\dlet_(s <- complete_heap F js h) completed_run (#assert b ;; c0) s) =
  lift_heap (complete_heap F js) (completed_run (#assert b ;; c1) h).
Proof.
move=> hc; under eq_dlet do rewrite completed_assert.
rewrite completed_assert; case: b hc => hc; first exact: hc is_true_true.
by rewrite /lift_heap dlet_unit_ext dmarginE.
Qed.

End Control.
End itsr_control.
