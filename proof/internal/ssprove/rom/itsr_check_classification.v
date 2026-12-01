(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_check_classification

    The terminal check and every frozen oracle preserve the classification
    of logged inputs, including their failure branches. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_classification itsr_query_classification
  itsr_read_classification itsr_queries itsr_charged itsr_checks
  itsr_frozen itsr_frozen_reads completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table
  itsr_classification itsr_query_classification itsr_read_classification
  itsr_queries itsr_charged itsr_checks itsr_frozen itsr_frozen_reads.
#[local] Open Scope package_scope.

Module itsr_check_classification.
Section CheckClassification.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).
Context (hd : LosslessCode (kh_dN F)).

Lemma hash_classified p q x h : frozen_state F p q h -> heap_classified F h ->
  forall out, out \in dinsupp (completed_run (hash_body F true q x) h) ->
    heap_classified F out.2.
Proof.
move=> hf hc out; rewrite /hash_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
exact: (charged_classified F true _ q x h hc (frozen_origins F p q h hf).2.1 out).
Qed.

Lemma check_tail_classified p q b x log h :
  frozen_state F p q h -> heap_classified F h -> log = get_heap h (itsr_log_loc F) ->
  forall out, out \in dinsupp
    (completed_run (check_tail F E parse true q b x log) h) -> heap_classified F out.2.
Proof.
move=> hf hc hl out; rewrite /check_tail completed_run_bind.
move=> /dinsupp_dlet [[[y|] h1] hy hout].
- have hf1 := frozen_charged F hd p q x h hf (Some y, h1) hy.
  have hc1 := charged_classified F true _ q x h hc
    (frozen_origins F p q h hf).2.1 (Some y, h1) hy.
  have hl1 := charged_read_get F true q x h (itsr_log_loc F)
    (Some y, h1) erefl erefl erefl erefl hy.
  have hr1 : forall z, z \in log -> getm (get_heap h1 (origins_loc F)) z != None.
  { rewrite hl -hl1; exact: frozen_log hf1. }
  move: hout; rewrite -in_dinsupp completed_run_bind
    => /dinsupp_dlet [[[entries|] h2] he hout].
  + have hc2 := entries_classified F E parse true log h1 hc1 hr1 (Some entries, h2) he.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    exact: heap_classified_put hc2.
  + have hc2 := entries_classified F E parse true log h1 hc1 hr1 (None, h2) he.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=; exact hc2.
- have hc1 := charged_classified F true _ q x h hc
    (frozen_origins F p q h hf).2.1 (None, h1) hy.
  move: hout; rewrite -in_dinsupp => /in_dunit -> /=; exact hc1.
Qed.

Lemma check_classified p q b x h : frozen_state F p q h -> heap_classified F h ->
  forall out, out \in dinsupp
    (completed_run (check_body F E parse true q b x) h) -> heap_classified F out.2.
Proof.
move=> hf hc out; rewrite /check_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
cbn [completed_run].
apply: (check_tail_classified p q b x _ _ _ _ erefl out).
- apply: frozen_write; try exact erefl.
  apply: frozen_write; try exact erefl.
  exact hf.
- apply: heap_classified_put; try exact erefl.
  apply: heap_classified_put; try exact erefl.
  exact hc.
Qed.

Context (hk : LosslessCode (kh_dK F)).

Lemma oracle_classified p q b o (x : src o) h :
  fhas (I_ITSR_rom F) o -> frozen_state F p q h -> heap_classified F h ->
  forall out, out \in dinsupp
    (completed_run (resolve (trace_game F E parse true p q b) o x) h) ->
    heap_classified F out.2.
Proof.
move=> ho hf hc; fmap_invert ho.
- rewrite query_resolve.
  exact: (query_classified F hk p x h (frozen_origins F p q h hf).1 hc).
- rewrite check_resolve; exact: check_classified hf hc.
- rewrite hash_resolve; exact: hash_classified hf hc.
Qed.

End CheckClassification.
End itsr_check_classification.
