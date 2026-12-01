(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_state

    Finite slot ranges and the heap invariant for the lazy trace model. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import itsr itsr_trace itsr_table.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table.
#[local] Open Scope package_scope.

Module itsr_state.

Definition all_slots p q : seq slot :=
  [seq direct_slot i | i <- iota 0 q] ++
  [seq challenge_slot j | j <- iota 0 p].

Lemma slot_kind_mem (b c : bool) i n :
  ((b,i) \in [seq (c,j) | j <- iota 0 n]) = ((b == c) && (i < n)%nat).
Proof.
apply/mapP/andP.
- move=> [j hj [-> ->]].
  split; first exact: eqxx.
  by move: hj; rewrite mem_iota leq0n add0n.
- move=> [/eqP -> hi]; exists i; last by [].
  by rewrite mem_iota leq0n add0n.
Qed.

Lemma all_slots_mem p q s : (s \in all_slots p q) = slots_before p q s.
Proof.
case: s => [b i].
rewrite /all_slots /direct_slot /challenge_slot mem_cat !slot_kind_mem.
by case: b; rewrite /slots_before /= ?orbF.
Qed.

Lemma all_slots_unique p q : uniq (all_slots p q).
Proof.
rewrite /all_slots cat_uniq.
have hd : injective direct_slot by move=> i j [he].
have hc : injective challenge_slot by move=> i j [he].
rewrite (map_inj_uniq hd) (map_inj_uniq hc) !iota_uniq andbT /=.
apply/negP=>/hasP [s hs hsc].
move/mapP: hs => [i hi he].
by move: hsc; rewrite he /direct_slot /challenge_slot slot_kind_mem.
Qed.

Section State.
Context (F : khf).

Definition table_state p q h := table_invariant F p q
  (get_heap h (origins_loc F)) (get_heap h (tape_loc F)) (get_heap h (map_loc F)).

Definition log_registered h := forall x, x \in get_heap h (itsr_log_loc F) ->
  getm (get_heap h (origins_loc F)) x != None.

Definition state_invariant p q h :=
  table_state (get_heap h itsr_count_loc) (get_heap h count_loc) h /\
  (get_heap h itsr_count_loc <= p)%nat /\
  (get_heap h count_loc <= q)%nat /\ log_registered h.

Lemma table_state_empty p q : table_state p q empty_heap.
Proof. rewrite /table_state !get_empty_heap; exact: table_invariant_empty. Qed.

Lemma state_invariant_empty p q : state_invariant p q empty_heap.
Proof.
rewrite /state_invariant !get_empty_heap.
split; first exact: table_state_empty.
split; first exact: leq0n.
split; first exact: leq0n.
by move=> x; rewrite get_empty_heap in_nil.
Qed.

Lemma table_state_put p q h (l : Location) (v : l) :
  (origins_loc F).1 != l.1 -> (tape_loc F).1 != l.1 -> (map_loc F).1 != l.1 ->
  table_state p q (set_heap h l v) = table_state p q h.
Proof.
move=> ho ht hm.
by rewrite /table_state (get_set_heap_neq h l v (origins_loc F) ho)
  (get_set_heap_neq h l v (tape_loc F) ht)
  (get_set_heap_neq h l v (map_loc F) hm).
Qed.

Lemma table_state_sample p q h tape table :
  table_state p q (set_heap (set_heap h (tape_loc F) tape) (map_loc F) table) =
  table_invariant F p q (get_heap h (origins_loc F)) tape table.
Proof.
rewrite /table_state
  (get_set_heap_neq (set_heap h (tape_loc F) tape) (map_loc F) table
    (origins_loc F) erefl)
  (get_set_heap_neq h (tape_loc F) tape (origins_loc F) erefl)
  (get_set_heap_neq (set_heap h (tape_loc F) tape) (map_loc F) table
    (tape_loc F) erefl).
by rewrite !get_set_heap_eq.
Qed.

End State.
End itsr_state.
