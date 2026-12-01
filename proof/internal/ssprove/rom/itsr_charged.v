(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_charged

    Charged reads preserve the state invariant and commute with completion. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle itsr itsr_trace itsr_table itsr_state itsr_slot_kernel
  itsr_registers itsr_control completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel itsr_registers itsr_control.
#[local] Open Scope package_scope.

Module itsr_charged.
Section Charged.
Context (F : khf).

Definition charged_read frozen q (x : hash_input F) : raw_code (kh_N F) :=
  i ← get count_loc ;; rom_charge count_id q ;;
  itsr_trace.read_hash F frozen (direct_slot i) x.

Lemma charged_read_run frozen q x h :
  completed_run (charged_read frozen q x) h =
  if (get_heap h count_loc < q)%nat then
    completed_run (itsr_trace.read_hash F frozen (direct_slot (get_heap h count_loc)) x)
      (set_heap h count_loc (get_heap h count_loc).+1)
  else dunit (None, h).
Proof.
rewrite /charged_read /rom_charge; cbn [bind completed_run].
case: (get_heap h count_loc < q)%nat.
- by rewrite assertD_true; cbn [bind completed_run].
- exact: completed_bind_fail.
Qed.

Lemma charged_read_state (hd : LosslessCode (kh_dN F)) p q x :
  completed_preserves (state_invariant F p q) (charged_read false q x).
Proof.
move=> h hi out; rewrite charged_read_run.
case hc : (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
move=> hout; case: hi => hi [hp [hq hl]].
set h' := set_heap h count_loc (get_heap h count_loc).+1 in hout *.
have hi' : table_state F (get_heap h itsr_count_loc) (get_heap h count_loc) h'.
{ rewrite /h' table_state_put //; exact hi. }
have hf : ~~ slots_before (get_heap h itsr_count_loc) (get_heap h count_loc)
  (direct_slot (get_heap h count_loc)) by rewrite /slots_before /direct_slot /= ltnn.
have hs : slots_before (get_heap h itsr_count_loc) (get_heap h count_loc).+1
  (direct_slot (get_heap h count_loc)) by rewrite /slots_before /direct_slot /= ltnSn.
have hiout := new_read_state F hd _ _ _ _ _ _ _ (leqnn _) (leqnSn _) hi' hf hs out hout.
have hc1 := read_hash_get F false _ _ h' itsr_count_loc out erefl erefl erefl hout.
have hc2 := read_hash_get F false _ _ h' count_loc out erefl erefl erefl hout.
have hr : log_registered F h'.
{ move=> z; rewrite /h'
    (get_set_heap_neq h count_loc _ (itsr_log_loc F) erefl)
    (get_set_heap_neq h count_loc _ (origins_loc F) erefl); exact: hl. }
have hrout := read_hash_log F false _ _ h' hr out hout.
rewrite /state_invariant hc1 hc2 /h' get_set_heap_eq get_set_heap_neq //.
Qed.

Lemma charged_read_kernel (hd : LosslessCode (kh_dN F)) p q x h :
  state_invariant F p q h ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h) completed_run (charged_read true q x) h') =
  lift_heap (complete_heap F (all_slots p q)) (completed_run (charged_read false q x) h).
Proof.
move=> [hi [hp [hq hl]]].
rewrite /charged_read /rom_charge; cbn [bind].
apply: (slot_kernel_get F (all_slots p q) count_loc (kh_N F) _ _ h erefl).
apply: (slot_kernel_get F (all_slots p q) count_loc (kh_N F) _ _ h erefl).
case hc : (get_heap h count_loc < q)%nat.
- rewrite assertD_true; cbn [bind].
  apply: (slot_kernel_put F (all_slots p q) count_loc (get_heap h count_loc).+1
    (kh_N F) _ _ h erefl).
  apply: (new_read_kernel F hd p q (get_heap h itsr_count_loc) (get_heap h count_loc)
    (get_heap h itsr_count_loc) (get_heap h count_loc).+1).
  + exact: leqnn.
  + exact: leqnSn.
  + exact hp.
  + exact hc.
  + by rewrite table_state_put.
  + by rewrite /slots_before /direct_slot /= ltnn.
  + by rewrite /slots_before /direct_slot /= ltnSn.
- rewrite assertD_false completed_bind_fail.
  under eq_dlet do rewrite completed_bind_fail.
  by rewrite /lift_heap dlet_unit_ext dmarginE.
Qed.

Lemma charged_read_get frozen q x h (l : Location) out :
  l.1 != count_loc.1 -> l.1 != (map_loc F).1 ->
  l.1 != (tape_loc F).1 -> l.1 != (origins_loc F).1 ->
  out \in dinsupp (completed_run (charged_read frozen q x) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hc hm ht ho; rewrite charged_read_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
move=> hout.
rewrite (read_hash_get F frozen _ _ _ l out hm ht ho hout).
exact: get_set_heap_neq.
Qed.

End Charged.
End itsr_charged.
