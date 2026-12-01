(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_checks

    HASH and terminal ICHECK preserve the trace invariant and commute
    with full-output slot completion. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle itsr itsr_trace itsr_table itsr_state itsr_slot_kernel
  itsr_entries itsr_control itsr_charged completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel itsr_entries itsr_control itsr_charged.
#[local] Open Scope package_scope.

Module itsr_checks.
Section Checks.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Definition hash_body frozen q (x : hash_input F) : raw_code (kh_N F) :=
  done ← get itsr_done_loc ;; #assert ~~ done ;; charged_read F frozen q x.

Lemma hash_resolve frozen p q b x :
  resolve (trace_game F E parse frozen p q b) (HASH, (hash_input F, kh_N F)) x =
  hash_body frozen q x.
Proof. Timeout 60 by rewrite /trace_game /resolve /= coerce_kleisliE. Qed.

Lemma hash_state (hd : LosslessCode (kh_dN F)) p q x :
  completed_preserves (state_invariant F p q) (hash_body false q x).
Proof.
move=> h hi out; rewrite /hash_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
exact: (charged_read_state F hd p q x h hi out).
Qed.

Lemma hash_kernel (hd : LosslessCode (kh_dN F)) p q x h :
  state_invariant F p q h ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h) completed_run (hash_body true q x) h') =
  lift_heap (complete_heap F (all_slots p q)) (completed_run (hash_body false q x) h).
Proof.
move=> hi; rewrite /hash_body.
apply: (slot_kernel_get F (all_slots p q) itsr_done_loc (kh_N F) _ _ h erefl).
apply: (slot_kernel_assert F (all_slots p q) (kh_N F)) => _.
exact: (charged_read_kernel F hd p q x h hi).
Qed.

Definition check_tail frozen q b (x : hash_input F) log : raw_code 'bool :=
  y ← charged_read F frozen q x ;;
  entries ← itsr_trace.read_entries F E parse frozen log ;;
  let won := (x \notin log) && fsubset (parse x.2 y) entries in
  #put won_loc := won ;; ret (b && won).

Lemma check_tail_state (hd : LosslessCode (kh_dN F)) p q b x log h :
  state_invariant F p q h -> log = get_heap h (itsr_log_loc F) ->
  forall out, out \in dinsupp (completed_run (check_tail false q b x log) h) ->
  state_invariant F p q out.2.
Proof.
move=> hi he out; rewrite /check_tail completed_run_bind.
move=> /dinsupp_dlet [[[y|] h1] hy hout].
- have hi1 := charged_read_state F hd p q x h hi (Some y, h1) hy.
  have he1 := charged_read_get F false q x h (itsr_log_loc F) (Some y, h1)
    erefl erefl erefl erefl hy.
  have hr : forall z, z \in log -> getm (get_heap h1 (origins_loc F)) z != None.
  { rewrite he -he1; exact hi1.2.2.2. }
  move: hout; rewrite -in_dinsupp completed_run_bind => /dinsupp_dlet [[[entries|] h2] he2 hout].
  + have hi2 := entries_invariant F E parse hd p q log h1 hi1 hr (Some entries, h2) he2.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    exact: state_invariant_put hi2.
  + have hi2 := entries_invariant F E parse hd p q log h1 hi1 hr (None, h2) he2.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    exact hi2.
- have hi1 := charged_read_state F hd p q x h hi (None, h1) hy.
  move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
  exact hi1.
Qed.

Lemma check_tail_kernel (hd : LosslessCode (kh_dN F)) p q b x log h :
  state_invariant F p q h -> log = get_heap h (itsr_log_loc F) ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h) completed_run (check_tail true q b x log) h') =
  lift_heap (complete_heap F (all_slots p q)) (completed_run (check_tail false q b x log) h).
Proof.
move=> hi he; rewrite /check_tail.
apply: itsr_kernel_bind_support (charged_read_kernel F hd p q x h hi) _.
move=> y h1 hy.
have hi1 := charged_read_state F hd p q x h hi (Some y, h1) hy.
have he1 := charged_read_get F false q x h (itsr_log_loc F) (Some y, h1)
  erefl erefl erefl erefl hy.
have hr : forall z, z \in log -> getm (get_heap h1 (origins_loc F)) z != None.
{ rewrite he -he1; exact hi1.2.2.2. }
apply: completed_kernel_bind
  (entries_kernel F E parse hd p q _ _ log h1 hi1.2.1 hi1.2.2.1 hi1.1 hr) _.
move=> entries h2.
apply: (slot_kernel_put F (all_slots p q) won_loc _ 'bool _ _ h2 erefl).
exact: slot_kernel_ret.
Qed.

Definition check_body frozen q b (x : hash_input F) : raw_code 'bool :=
  done ← get itsr_done_loc ;; #assert ~~ done ;;
  #put itsr_done_loc := true ;;
  #put (candidate_loc F) := Some x ;;
  log ← get (itsr_log_loc F) ;; check_tail frozen q b x log.

Lemma check_resolve frozen p q b x :
  resolve (trace_game F E parse frozen p q b) (ICHECK, (hash_input F, 'bool)) x =
  check_body frozen q b x.
Proof.
Timeout 60 rewrite /trace_game /resolve /= coerce_kleisliE.
rewrite /check_body /check_tail /charged_read /rom_charge /itsr_trace.read_hash /register.
apply: congr1; apply: functional_extensionality => done.
case: done; first reflexivity.
cbn [negb assertD bind].
apply: congr1; apply: congr1.
apply: congr1; apply: functional_extensionality => log.
cbn [bind].
apply: congr1; apply: functional_extensionality => i.
apply: congr1; apply: functional_extensionality => j.
rewrite bind_assoc.
by cbn [bind].
Qed.

Lemma check_state (hd : LosslessCode (kh_dN F)) p q b x :
  completed_preserves (state_invariant F p q) (check_body false q b x).
Proof.
move=> h hi out; rewrite /check_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
cbn [completed_run].
apply: (check_tail_state hd p q b x _ _ _ erefl out).
apply: state_invariant_put _; try exact erefl.
apply: state_invariant_put hi; try exact erefl.
Qed.

Lemma check_kernel (hd : LosslessCode (kh_dN F)) p q b x h :
  state_invariant F p q h ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h) completed_run (check_body true q b x) h') =
  lift_heap (complete_heap F (all_slots p q)) (completed_run (check_body false q b x) h).
Proof.
move=> hi; rewrite /check_body.
apply: (slot_kernel_get F (all_slots p q) itsr_done_loc 'bool _ _ h erefl).
apply: (slot_kernel_assert F (all_slots p q) 'bool) => _.
apply: (slot_kernel_put F (all_slots p q) itsr_done_loc true 'bool _ _ h erefl).
apply: (slot_kernel_put F (all_slots p q) (candidate_loc F) (Some x) 'bool _ _ _ erefl).
apply: (slot_kernel_get F (all_slots p q) (itsr_log_loc F) 'bool _ _ _ erefl).
apply: (check_tail_kernel hd p q b x _ _ _ erefl).
apply: state_invariant_put _; try exact erefl.
apply: state_invariant_put hi; try exact erefl.
Qed.

End Checks.
End itsr_checks.
