(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_entries

    Completion commutes with evaluation of an already registered log. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle itsr itsr_trace itsr_table itsr_state itsr_slot_kernel itsr_reads itsr_registers
  completion completed_invariant completed_kernel heap_erasure smtcr_seed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel itsr_reads itsr_registers.
#[local] Open Scope package_scope.

Module itsr_entries.
Section Entries.
Context (F : khf).

Lemma slot_kernel_ret js (A : choiceType) (a : A) h :
  (\dlet_(h' <- complete_heap F js h) completed_run (ret a) h') =
  lift_heap (complete_heap F js) (completed_run (ret a) h).
Proof. by rewrite /lift_heap /= dlet_unit_ext dmarginE. Qed.

Context (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Lemma entries_state (hd : LosslessCode (kh_dN F)) p q log h :
  table_state F p q h ->
  (forall x, x \in log -> getm (get_heap h (origins_loc F)) x != None) ->
  forall out, out \in dinsupp (completed_run (itsr_trace.read_entries F E parse false log) h) ->
  table_state F p q out.2 /\ get_heap out.2 (origins_loc F) = get_heap h (origins_loc F).
Proof.
elim: log h => [|x log ih] h hi hl out.
- by move=> /in_dunit ->.
- have hx := hl x (mem_head x log).
  case ho : (getm (get_heap h (origins_loc F)) x) => [old|]; last by rewrite ho eqxx in hx.
  cbn [itsr_trace.read_entries]; rewrite completed_run_bind.
  rewrite (read_hash_registered F false _ _ _ old ho).
  move=> /dinsupp_dlet [[[y|] h'] hy hout].
  + have hi' := read_value_state F hd _ _ _ _ _ hi ho (Some y, h') hy.
    have he := read_value_get F false old x h (origins_loc F) (Some y, h') erefl erefl hy.
    have hl' : forall z, z \in log -> getm (get_heap h' (origins_loc F)) z != None.
    { move=> z hz; rewrite he; apply: hl; by rewrite in_cons hz orbT. }
    move: hout; rewrite -in_dinsupp completed_run_bind => /dinsupp_dlet [[[v|] h''] hv hout].
    * have [hii hee] := ih h' hi' hl' (Some v, h'') hv.
      move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
      split; first exact hii.
      exact: eq_trans hee he.
    * have [hii hee] := ih h' hi' hl' (None, h'') hv.
      move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
      split; first exact hii.
      exact: eq_trans hee he.
  + move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    split.
    * exact: (read_value_state F hd _ _ _ _ _ hi ho (None, h') hy).
    * exact: (read_value_get F false old x h (origins_loc F) (None, h') erefl erefl hy).
Qed.

Lemma entries_kernel (hd : LosslessCode (kh_dN F)) p q np nq log h :
  (np <= p)%nat -> (nq <= q)%nat -> table_state F np nq h ->
  (forall x, x \in log -> getm (get_heap h (origins_loc F)) x != None) ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h)
    completed_run (itsr_trace.read_entries F E parse true log) h') =
  lift_heap (complete_heap F (all_slots p q))
    (completed_run (itsr_trace.read_entries F E parse false log) h).
Proof.
move=> hp hq; elim: log h => [|x log ih] h hi hl.
- exact: slot_kernel_ret.
- have hx := hl x (mem_head x log).
  case ho : (getm (get_heap h (origins_loc F)) x) => [old|]; last by rewrite ho eqxx in hx.
  cbn [itsr_trace.read_entries].
  apply: itsr_kernel_bind_support
    (registered_read_kernel F hd p q np nq _ _ _ old hp hq hi ho) _.
  move=> y h' hy.
  rewrite (read_hash_registered F false _ _ _ old ho) in hy.
  have hi' := read_value_state F hd _ _ _ _ _ hi ho (Some y, h') hy.
  have he := read_value_get F false old x h (origins_loc F) (Some y, h') erefl erefl hy.
  have hl' : forall z, z \in log -> getm (get_heap h' (origins_loc F)) z != None.
  { move=> z hz; rewrite he; apply: hl; by rewrite in_cons hz orbT. }
  apply: completed_kernel_bind (ih h' hi' hl') _.
  move=> v h''; exact: slot_kernel_ret.
Qed.

Lemma entries_small_valid (I : Interface) frozen log :
  ValidCode [fmap map_loc F; tape_loc F; origins_loc F] I
    (itsr_trace.read_entries F E parse frozen log).
Proof.
elim: log => [|x log ih]; cbn [itsr_trace.read_entries]; first exact: valid_ret.
apply: valid_bind (read_hash_small_valid F I frozen _ _) _.
move=> y; apply: valid_bind ih _.
move=> entries; exact: valid_ret.
Qed.

Lemma entries_get frozen log h (l : Location) out :
  l.1 != (map_loc F).1 -> l.1 != (tape_loc F).1 -> l.1 != (origins_loc F).1 ->
  out \in dinsupp (completed_run (itsr_trace.read_entries F E parse frozen log) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hm ht ho hout.
eapply (completed_frame_get [fmap map_loc F; tape_loc F; origins_loc F] l (get_heap h l)
  _ (itsr_trace.read_entries F E parse frozen log)
  (entries_small_valid [interface] frozen log) h erefl out hout).
Unshelve.
by move=> l' hl'; fmap_invert hl'.
Qed.

Lemma entries_invariant (hd : LosslessCode (kh_dN F)) p q log h :
  state_invariant F p q h ->
  (forall x, x \in log -> getm (get_heap h (origins_loc F)) x != None) ->
  forall out, out \in dinsupp (completed_run (itsr_trace.read_entries F E parse false log) h) ->
  state_invariant F p q out.2.
Proof.
move=> [hi [hp [hq hl]]] hr out hout.
have [hi' he] := entries_state hd _ _ log h hi hr out hout.
have hc := entries_get false log h itsr_count_loc out erefl erefl erefl hout.
have hdq := entries_get false log h count_loc out erefl erefl erefl hout.
have hlog := entries_get false log h (itsr_log_loc F) out erefl erefl erefl hout.
rewrite /state_invariant hc hdq.
split; first exact hi'.
split; first exact hp.
split; first exact hq.
move=> z hz; rewrite hlog in hz; rewrite he; exact: hl.
Qed.

End Entries.
End itsr_entries.
