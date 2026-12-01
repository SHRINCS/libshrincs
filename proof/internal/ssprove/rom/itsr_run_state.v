(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_run_state

    Every supported adaptive frozen run retains its initial full tape,
    origin classification, distinct pull times, and terminal certificate. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import byte_sampling.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_history itsr_queries itsr_checks itsr_frozen
  itsr_classification itsr_check_classification itsr_terminal itsr_terminal_checks
  itsr_frozen_answers itsr_query_update itsr_tapes itsr_tape_certificate
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_history itsr_queries
  itsr_checks itsr_frozen itsr_classification itsr_check_classification
  itsr_terminal itsr_terminal_checks itsr_frozen_answers itsr_query_update
  itsr_tapes itsr_tape_certificate.
#[local] Open Scope package_scope.

Module itsr_run_state.
Section RunState.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).
Context (hd : LosslessCode (kh_dN F)) (hk : LosslessCode (kh_dK F)).

Lemma query_tape p m t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t) (query_body F p m).
Proof.
move=> h he out; rewrite (query_run F hk).
case: (~~ get_heap h itsr_done_loc && (get_heap h itsr_count_loc < p)%nat);
  last by move=> /in_dunit ->.
move=> /dinsupp_dlet [k hkey hout].
move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
by rewrite query_update_get.
Qed.

Lemma hash_tape q x t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t) (hash_body F true q x).
Proof.
move=> h he out; rewrite /hash_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
exact: (frozen_charged_tape F q x t h he out).
Qed.

Lemma check_tail_tape q b x log t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t)
    (check_tail F E parse true q b x log).
Proof.
rewrite /check_tail.
apply: completed_preserves_bind (frozen_charged_tape F q x t) _.
move=> y; apply: completed_preserves_bind (frozen_entries_tape F E parse log t) _.
move=> entries h he out /= /in_dunit -> /=.
by rewrite get_set_heap_neq.
Qed.

Lemma check_tape q b x t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t)
    (check_body F E parse true q b x).
Proof.
move=> h he out; rewrite /check_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
cbn [completed_run]; apply: check_tail_tape.
by rewrite !get_set_heap_neq.
Qed.

Lemma oracle_tape p q b o (x : src o) t : fhas (I_ITSR_rom F) o ->
  completed_preserves (fun h => get_heap h (tape_loc F) = t)
    (resolve (trace_game F E parse true p q b) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve; exact: query_tape.
- rewrite check_resolve; exact: check_tape.
- rewrite hash_resolve; exact: hash_tape.
Qed.

Definition run_state p q t h := frozen_state F p q h /\ heap_classified F h /\
  pull_history h /\ terminal_state F E parse h /\ get_heap h (tape_loc F) = t.

Lemma run_state_oracle p q b o (x : src o) t : fhas (I_ITSR_rom F) o ->
  completed_preserves (run_state p q t) (resolve (trace_game F E parse true p q b) o x).
Proof.
move=> ho h [hf [hc [hh [ht he]]]] out hout.
split; first exact: (frozen_state_oracle F hd E parse p q b o x ho h hf out hout).
split; first exact: (oracle_classified F E parse hd hk p q b o x h ho hf hc out hout).
split; first exact: (oracle_history F E parse true p q b o x ho h hh out hout).
split; first exact: (oracle_terminal F E parse hd hk p q b o x h ho hf ht out hout).
exact: (oracle_tape p q b o x t ho h he out hout).
Qed.

Context (L : Locations) (sepL : fseparate L (itsr_trace.locations F)).

Lemma run_state_put p q t h (l : Location) (v : l) :
  fhas L l -> run_state p q t h -> run_state p q t (set_heap h l v).
Proof.
move=> hl [hf [hc [hh [ht he]]]].
have hn := notin_has_separate _ _ _ hl sepL.
move: hn; rewrite /itsr_trace.locations domm_union in_fsetU negb_or
  /itsr_rom.locations /ghost_locations !domm_mkfmap !inE !negb_or /=.
move=> /andP [/and5P [hlog hic hdone hmap hcount]
  /and5P [horig htape hpull hcand hwon]].
split; first exact: (frozen_state_put F L sepL p q h l v hl hf).
split.
- apply: (heap_classified_put F h l v _ _ _ hc); by rewrite eq_sym.
split.
- apply: (pull_history_put h l v _ _ hh); by rewrite eq_sym.
split.
- apply: (terminal_state_put F E parse h l v _ _ _ _ _ _ ht); by rewrite eq_sym.
- have htl : (tape_loc F).1 != l.1 by rewrite eq_sym.
  by rewrite (get_set_heap_neq h l v (tape_loc F) htl).
Qed.

Lemma adaptive_run_state p q b t (A : choiceType) (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom F) c) :
  completed_preserves (run_state p q t) (code_link c (trace_game F E parse true p q b)).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h hi; exact: (run_state_put p q t h l v hl hi).
- move=> o ho x; exact: (run_state_oracle p q b o x t ho).
Qed.

End RunState.

Lemma initial_run_state (E : ordType)
    (parse : kh_M shrincs_itsr_khf -> kh_N shrincs_itsr_khf -> {fset E}) p q us vs :
  run_state shrincs_itsr_khf E parse p q (pack_tape p q us vs)
    (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs)).
Proof.
split; first exact: initial_frozen_state.
split.
- apply: heap_classified_put; try exact erefl; exact: heap_classified_empty.
split.
- apply: pull_history_put; try exact erefl; exact: pull_history_empty.
split.
- apply: terminal_state_false; by rewrite get_set_heap_neq // get_empty_heap.
- by rewrite get_set_heap_eq.
Qed.

Lemma fixed_tape_run_state (E : ordType)
    (parse : kh_M shrincs_itsr_khf -> kh_N shrincs_itsr_khf -> {fset E}) p q b us vs
    (L : Locations) (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf))
    (A : choiceType) (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c) out :
  out \in dinsupp (completed_run
    (code_link c (trace_game shrincs_itsr_khf E parse true p q b))
    (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs))) ->
  run_state shrincs_itsr_khf E parse p q (pack_tape p q us vs) out.2.
Proof.
exact: (adaptive_run_state shrincs_itsr_khf E parse (dBytes_lossless 32)
  (dBytes_lossless 16) L sepL p q b (pack_tape p q us vs) A c vc _
  (initial_run_state E parse p q us vs) out).
Qed.

End itsr_run_state.
