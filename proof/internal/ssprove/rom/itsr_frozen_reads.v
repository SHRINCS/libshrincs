(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_frozen_reads

    Extract registered-log information from the completed invariant and
    preserve it through charged reads and control-state writes. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_state itsr_slot_kernel itsr_control itsr_charged
  itsr_frozen itsr_image completion completed_invariant.
From mathcomp Require Import distr.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_state
  itsr_slot_kernel itsr_control itsr_charged itsr_frozen.
#[local] Open Scope package_scope.

Module itsr_frozen_reads.
Section FrozenReads.
Context (F : khf).

Lemma frozen_charged (hd : LosslessCode (kh_dN F)) p q x :
  completed_preserves (frozen_state F p q) (charged_read F true q x).
Proof.
apply: (kernel_image_preserves _ _ _ _ (charged_read F false q x)).
- move=> h hi; exact: (charged_read_kernel F hd p q x h hi).
- exact: charged_read_state.
Qed.

Lemma frozen_log p q h : frozen_state F p q h -> log_registered F h.
Proof.
move=> [h0 [hi hh]] z.
have ho := complete_heap_get F (all_slots p q) h0 (origins_loc F) erefl h hh.
have hl := complete_heap_get F (all_slots p q) h0 (itsr_log_loc F) erefl h hh.
rewrite ho hl; exact: hi.2.2.2.
Qed.

Lemma frozen_write p q h (l : Location) (v : l) :
  (origins_loc F).1 != l.1 -> (tape_loc F).1 != l.1 -> (map_loc F).1 != l.1 ->
  itsr_count_loc.1 != l.1 -> count_loc.1 != l.1 -> (itsr_log_loc F).1 != l.1 ->
  frozen_state F p q h -> frozen_state F p q (set_heap h l v).
Proof.
move=> ho ht hm hc hd hl.
apply: (kernel_image_put (complete_heap F (all_slots p q))
  (state_invariant F p q) h l v).
- move=> h0; apply: complete_heap_put; by rewrite eq_sym.
- move=> h0 hi; exact: state_invariant_put ho ht hm hc hd hl hi.
Qed.

End FrozenReads.
End itsr_frozen_reads.
