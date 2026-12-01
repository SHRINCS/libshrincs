(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_terminal_checks

    A successful terminal check establishes the full tape coverage
    certificate. All oracle aborts preserve this certificate invariant. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_entries itsr_charged itsr_queries itsr_checks
  itsr_frozen itsr_frozen_reads itsr_frozen_values itsr_frozen_answers
  itsr_read_classification itsr_query_update itsr_terminal
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_entries itsr_charged
  itsr_queries itsr_checks itsr_frozen itsr_frozen_reads itsr_frozen_values
  itsr_frozen_answers itsr_read_classification itsr_query_update itsr_terminal.
#[local] Open Scope package_scope.

Module itsr_terminal_checks.
Section TerminalRecord.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Lemma terminal_record h x s y entries :
  get_heap h (candidate_loc F) = Some x ->
  getm (get_heap h (origins_loc F)) x = Some s ->
  getm (get_heap h (tape_loc F)) s = Some y ->
  get_heap h itsr_done_loc ->
  entries = tape_entries F E parse h (get_heap h (itsr_log_loc F)) ->
  terminal_state F E parse (set_heap h won_loc
    ((x \notin get_heap h (itsr_log_loc F)) && fsubset (parse x.2 y) entries)).
Proof.
move=> hc ho ht hd he.
rewrite /terminal_state get_set_heap_eq => /andP [hx hw].
split; first by rewrite get_set_heap_neq.
apply: (terminal_witness_transfer F E parse h _ _ _ _ _ _).
- exact: get_set_heap_neq.
- exact: get_set_heap_neq.
- exact: get_set_heap_neq.
- exact: get_set_heap_neq.
- exists x, s, y; by rewrite -he.
Qed.

Context (hd : LosslessCode (kh_dN F)).

Lemma check_tail_terminal p q b x log h :
  frozen_state F p q h -> ~~ get_heap h won_loc -> get_heap h itsr_done_loc ->
  get_heap h (candidate_loc F) = Some x -> log = get_heap h (itsr_log_loc F) ->
  forall out, out \in dinsupp (completed_run (check_tail F E parse true q b x log) h) ->
    terminal_state F E parse out.2.
Proof.
move=> hf hw hdone hc hl out; rewrite /check_tail completed_run_bind.
move=> /dinsupp_dlet [[[y|] h1] hy hout].
- have hf1 := frozen_charged F hd p q x h hf (Some y, h1) hy.
  have hc1 := frozen_charged_cache F q x h (frozen_cache F p q h hf) (Some y, h1) hy.
  have [s [ho1 ht0]] := frozen_charged_answer F q x h y h1 (frozen_cache F p q h hf) hy.
  have ht1 := frozen_charged_tape F q x _ h erefl (Some y, h1) hy.
  have hlog1 := charged_read_get F true q x h (itsr_log_loc F)
    (Some y, h1) erefl erefl erefl erefl hy.
  have hcand1 := charged_read_get F true q x h (candidate_loc F)
    (Some y, h1) erefl erefl erefl erefl hy.
  have hdone1 := charged_read_get F true q x h itsr_done_loc
    (Some y, h1) erefl erefl erefl erefl hy.
  have hwon1 := charged_read_get F true q x h won_loc
    (Some y, h1) erefl erefl erefl erefl hy.
  have hr1 : forall z, z \in log -> getm (get_heap h1 (origins_loc F)) z != None.
  { rewrite hl -hlog1; exact: frozen_log hf1. }
  move: hout; rewrite -in_dinsupp completed_run_bind
    => /dinsupp_dlet [[[entries|] h2] he hout].
  + have ho2 := entries_registered_origins F E parse true log h1 hr1 (Some entries, h2) he.
    have ht2 := frozen_entries_tape F E parse log _ h1 erefl (Some entries, h2) he.
    have hlog2 := entries_get F E parse true log h1 (itsr_log_loc F)
      (Some entries, h2) erefl erefl erefl he.
    have hcand2 := entries_get F E parse true log h1 (candidate_loc F)
      (Some entries, h2) erefl erefl erefl he.
    have hdone2 := entries_get F E parse true log h1 itsr_done_loc
      (Some entries, h2) erefl erefl erefl he.
    have hentries := frozen_entries_answer F E parse log h1 entries h2 hc1 hr1 he.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    have hl2 : log = get_heap h2 (itsr_log_loc F) by rewrite hlog2 hlog1.
    rewrite hl2.
    apply: (terminal_record h2 x s y entries).
    * by rewrite hcand2 hcand1.
    * by rewrite ho2.
    * by rewrite ht2 ht1.
    * by rewrite hdone2 hdone1.
    * by rewrite hentries /tape_entries ho2 ht2 -hl2.
  + move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    apply: terminal_state_false.
    by rewrite (entries_get F E parse true log h1 won_loc
      (None, h2) erefl erefl erefl he) hwon1.
- move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
  apply: terminal_state_false.
  by rewrite (charged_read_get F true q x h won_loc
    (None, h1) erefl erefl erefl erefl hy).
Qed.

Lemma terminal_before_check h : terminal_state F E parse h ->
  ~~ get_heap h itsr_done_loc -> ~~ get_heap h won_loc.
Proof.
move=> hs hn; apply/negP=> hw.
have hd0 := (hs hw).1; by rewrite hd0 in hn.
Qed.

Lemma check_terminal p q b x h : frozen_state F p q h -> terminal_state F E parse h ->
  forall out, out \in dinsupp (completed_run (check_body F E parse true q b x) h) ->
    terminal_state F E parse out.2.
Proof.
move=> hf hs out; rewrite /check_body; cbn [completed_run]; rewrite completed_assert.
case hd' : (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
have hw := terminal_before_check h hs hd'.
cbn [completed_run].
apply: (check_tail_terminal p q b x _ _ _ _ _ _ erefl out).
- apply: frozen_write; try exact erefl.
  apply: frozen_write; try exact erefl; exact hf.
- by rewrite !get_set_heap_neq.
- by rewrite get_set_heap_neq // get_set_heap_eq.
- by rewrite get_set_heap_eq.
Qed.

Lemma query_update_get j k m h (l : Location) :
  l.1 != (itsr_log_loc F).1 -> l.1 != pulls_loc.1 ->
  l.1 != (origins_loc F).1 -> l.1 != itsr_count_loc.1 ->
  get_heap (query_update F j k m h) l = get_heap h l.
Proof.
move=> hl hp ho hc; rewrite /query_update.
rewrite (get_set_heap_neq _ (itsr_log_loc F) _ l hl).
rewrite (pulled_heap_get _ _ _ l hp).
rewrite (registered_heap_get F _ _ _ l ho).
exact: (get_set_heap_neq h itsr_count_loc j.+1 l hc).
Qed.

Context (hk : LosslessCode (kh_dK F)).

Lemma query_terminal p m :
  completed_preserves (terminal_state F E parse) (query_body F p m).
Proof.
move=> h hs out; rewrite (query_run F hk).
case hg : (~~ get_heap h itsr_done_loc && (get_heap h itsr_count_loc < p)%nat);
  last by move=> /in_dunit ->.
have hw := terminal_before_check h hs (andP hg).1.
move=> /dinsupp_dlet [k hkey hout].
move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
apply: terminal_state_false.
by rewrite query_update_get.
Qed.

Lemma hash_terminal q x :
  completed_preserves (terminal_state F E parse) (hash_body F true q x).
Proof.
move=> h hs out; rewrite /hash_body; cbn [completed_run]; rewrite completed_assert.
case hd' : (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
have hw := terminal_before_check h hs hd'.
move=> hout; apply: terminal_state_false.
by rewrite (charged_read_get F true q x h won_loc out erefl erefl erefl erefl hout).
Qed.

Lemma oracle_terminal p q b o (x : src o) h :
  fhas (I_ITSR_rom F) o -> frozen_state F p q h -> terminal_state F E parse h ->
  forall out, out \in dinsupp
    (completed_run (resolve (trace_game F E parse true p q b) o x) h) ->
    terminal_state F E parse out.2.
Proof.
move=> ho hf hs; fmap_invert ho.
- rewrite query_resolve; exact: query_terminal hs.
- rewrite check_resolve; exact: check_terminal hf hs.
- rewrite hash_resolve; exact: hash_terminal hs.
Qed.

End TerminalRecord.
End itsr_terminal_checks.
