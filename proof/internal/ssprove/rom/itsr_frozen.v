(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_frozen

    The frozen-game invariant is the image of the lazy-game invariant
    under completion. This reuses the already proved adaptive coupling. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_state itsr_slot_kernel itsr_adaptive itsr_image
  completion completed_invariant.
From mathcomp Require Import distr.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel itsr_adaptive.
#[local] Open Scope package_scope.

Module itsr_frozen.
Section FrozenState.
Context (F : khf).

Definition frozen_state p q :=
  kernel_image (complete_heap F (all_slots p q)) (state_invariant F p q).

Lemma frozen_state_oracle (hd : LosslessCode (kh_dN F)) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) p q b o (x : src o) :
  fhas (I_ITSR_rom F) o ->
  completed_preserves (frozen_state p q) (resolve (trace_game F E parse true p q b) o x).
Proof.
move=> ho; apply: (kernel_image_preserves _ _ _ _
  (resolve (trace_game F E parse false p q b) o x)).
- move=> h hi; exact: (oracle_kernel F E parse hd p q b o x h ho hi).
- exact: (oracle_state F E parse hd p q b o x ho).
Qed.

Lemma frozen_state_put (L : Locations) (sepL : fseparate L (itsr_trace.locations F))
    p q h (l : Location) (v : l) :
  fhas L l -> frozen_state p q h -> frozen_state p q (set_heap h l v).
Proof.
move=> hl; apply: kernel_image_put.
- move=> h0; exact: complete_heap_put (private_tape F L sepL l hl).
- move=> h0 hi; exact: (private_state_put F L sepL p q h0 l v hl hi).
Qed.

Lemma frozen_origins p q h : frozen_state p q h ->
  origin_unique F (get_heap h (origins_loc F)) /\
  origins_bounded F (get_heap h itsr_count_loc) (get_heap h count_loc)
    (get_heap h (origins_loc F)) /\
  (get_heap h itsr_count_loc <= p)%nat /\ (get_heap h count_loc <= q)%nat.
Proof.
move=> [h0 [hi hh]].
have ho := complete_heap_get F (all_slots p q) h0 (origins_loc F) erefl h hh.
have hc := complete_heap_get F (all_slots p q) h0 itsr_count_loc erefl h hh.
have hd := complete_heap_get F (all_slots p q) h0 count_loc erefl h hh.
rewrite ho hc hd.
split; first exact hi.1.1.
split; first exact hi.1.2.2.1.
by split; [exact hi.2.1 | exact hi.2.2.1].
Qed.

End FrozenState.
End itsr_frozen.
