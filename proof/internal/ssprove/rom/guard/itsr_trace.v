(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.itsr_trace

    The auxiliary lazy and frozen trace games retain the public protocol
    guards. Their terminal budget check precedes all dependence on the bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle itsr itsr_trace itsr_queries itsr_checks itsr_charged.
From mathcomp Require Import distr.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_queries
  itsr_checks itsr_charged.
#[local] Open Scope package_scope.

Section TraceGuards.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E})
  (frozen : bool) (p q : nat).

Lemma trace_query_bit_free (m : kh_M F) n answer :
  AdvOf (trace_game F E parse frozen p q)
    (guard_calls (IQUERY,(kh_M F,kh_K F)) m n answer) = 0%R.
Proof. apply:guard_adv_oracle_eq; by rewrite !query_resolve. Qed.

Lemma trace_hash_bit_free (x : hash_input F) n answer :
  AdvOf (trace_game F E parse frozen p q)
    (guard_calls (HASH,(hash_input F,kh_N F)) x n answer) = 0%R.
Proof. apply:guard_adv_oracle_eq; by rewrite !hash_resolve. Qed.

Lemma trace_query_done_abort b (m : kh_M F) h :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (trace_game F E parse frozen p q b)
    (IQUERY,(kh_M F,kh_K F)) m) h = Pr_code fail h.
Proof.
move=>hd; rewrite query_resolve /query_body Pr_code_get; by rewrite hd.
Qed.

Lemma trace_query_budget_abort b (m : kh_M F) h :
  get_heap h itsr_done_loc = false ->
  (p <= get_heap h itsr_count_loc)%nat ->
  Pr_code (resolve (trace_game F E parse frozen p q b)
    (IQUERY,(kh_M F,kh_K F)) m) h = Pr_code fail h.
Proof.
move=>hd hp.
rewrite query_resolve /query_body Pr_code_get hd /= Pr_code_get ltnNge hp; by [].
Qed.

Lemma trace_check_done_abort b (x : hash_input F) h :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (trace_game F E parse frozen p q b)
    (ICHECK,(hash_input F,'bool)) x) h = Pr_code fail h.
Proof.
move=>hd; rewrite check_resolve /check_body Pr_code_get; by rewrite hd.
Qed.

Lemma trace_hash_done_abort b (x : hash_input F) h :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (trace_game F E parse frozen p q b)
    (HASH,(hash_input F,kh_N F)) x) h = Pr_code fail h.
Proof.
move=>hd; rewrite hash_resolve /hash_body Pr_code_get; by rewrite hd.
Qed.

Lemma trace_check_budget_abort b (x : hash_input F) h :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (trace_game F E parse frozen p q b)
    (ICHECK,(hash_input F,'bool)) x) h = Pr_code fail h.
Proof.
move=>hq; rewrite check_resolve /check_body Pr_code_get.
case:(get_heap h itsr_done_loc)=>//=.
rewrite 2!Pr_code_put Pr_code_get /check_tail /charged_read Pr_code_get
  /rom_charge Pr_code_get.
rewrite (get_set_heap_neq (set_heap h itsr_done_loc true) (candidate_loc F) _
  count_loc erefl) (get_set_heap_neq h itsr_done_loc true count_loc erefl)
  ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma trace_hash_budget_abort b (x : hash_input F) h :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (trace_game F E parse frozen p q b)
    (HASH,(hash_input F,kh_N F)) x) h = Pr_code fail h.
Proof.
move=>hq; rewrite hash_resolve /hash_body Pr_code_get.
case:(get_heap h itsr_done_loc)=>//=.
rewrite /charged_read Pr_code_get /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.
End TraceGuards.

Lemma trace_check_zero_budget (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) frozen p (x : hash_input F) answer :
  AdvOf (trace_game F E parse frozen p 0)
    (guard_calls (ICHECK,(hash_input F,'bool)) x 1 answer) = 0%R.
Proof.
apply:guard_adv_eq.
cbn [guard_repeat code_link].
rewrite 2!Pr_code_bind
  (trace_check_budget_abort F E parse frozen p 0 true x empty_heap (leq0n _))
  (trace_check_budget_abort F E parse frozen p 0 false x empty_heap (leq0n _)).
by [].
Qed.
