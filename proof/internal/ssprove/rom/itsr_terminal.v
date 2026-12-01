(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_terminal

    A recorded win certifies a fresh candidate and actual coverage by
    parsed values at the registered log's full-output tape slots. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import itsr itsr_trace itsr_frozen_answers.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_frozen_answers.
#[local] Open Scope package_scope.

Module itsr_terminal.
Section Terminal.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Definition terminal_witness h := exists x s y,
  get_heap h (candidate_loc F) = Some x /\
  getm (get_heap h (origins_loc F)) x = Some s /\
  getm (get_heap h (tape_loc F)) s = Some y /\
  x \notin get_heap h (itsr_log_loc F) /\
  fsubset (parse x.2 y) (tape_entries F E parse h (get_heap h (itsr_log_loc F))).
Definition terminal_state h :=
  get_heap h won_loc -> get_heap h itsr_done_loc /\ terminal_witness h.

Lemma terminal_state_false h : ~~ get_heap h won_loc -> terminal_state h.
Proof. by move=> hn hw; rewrite hw in hn. Qed.

Lemma terminal_state_empty : terminal_state empty_heap.
Proof. apply: terminal_state_false; by rewrite get_empty_heap. Qed.

Lemma terminal_witness_transfer h h' :
  get_heap h' (candidate_loc F) = get_heap h (candidate_loc F) ->
  get_heap h' (origins_loc F) = get_heap h (origins_loc F) ->
  get_heap h' (tape_loc F) = get_heap h (tape_loc F) ->
  get_heap h' (itsr_log_loc F) = get_heap h (itsr_log_loc F) ->
  terminal_witness h -> terminal_witness h'.
Proof.
move=> hc ho ht hl; rewrite /terminal_witness /tape_entries hc ho ht hl; by [].
Qed.

Lemma terminal_state_put h (l : Location) (v : l) :
  won_loc.1 != l.1 -> itsr_done_loc.1 != l.1 -> (candidate_loc F).1 != l.1 ->
  (origins_loc F).1 != l.1 -> (tape_loc F).1 != l.1 -> (itsr_log_loc F).1 != l.1 ->
  terminal_state h -> terminal_state (set_heap h l v).
Proof.
move=> hw hd hc ho ht hl hs.
rewrite /terminal_state (get_set_heap_neq h l v won_loc hw) => hb.
have [hdone htw] := hs hb; split.
- by rewrite (get_set_heap_neq h l v itsr_done_loc hd).
- apply: (terminal_witness_transfer h (set_heap h l v) _ _ _ _ htw).
  + exact: (get_set_heap_neq h l v (candidate_loc F) hc).
  + exact: (get_set_heap_neq h l v (origins_loc F) ho).
  + exact: (get_set_heap_neq h l v (tape_loc F) ht).
  + exact: (get_set_heap_neq h l v (itsr_log_loc F) hl).
Qed.

End Terminal.
End itsr_terminal.
