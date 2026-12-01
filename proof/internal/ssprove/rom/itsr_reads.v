(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_reads

    Heap invariants and slot completion for registered reads. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle itsr itsr_trace itsr_table itsr_state itsr_slot_kernel
  completion completed_invariant completed_kernel heap_erasure smtcr_seed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel.
#[local] Open Scope package_scope.

Module itsr_reads.
Section ReadState.
Context (F : khf).

Lemma read_value_small_valid (I : Interface) frozen s x :
  ValidCode [fmap map_loc F; tape_loc F] I (read_value F frozen s x).
Proof. rewrite /read_value; ssprove_valid. Qed.

Lemma read_value_get frozen s x h (l : Location) out :
  l.1 != (map_loc F).1 -> l.1 != (tape_loc F).1 ->
  out \in dinsupp (completed_run (read_value F frozen s x) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hm ht hout.
eapply (completed_frame_get [fmap map_loc F; tape_loc F] l (get_heap h l)
  _ (read_value F frozen s x)
  (read_value_small_valid [interface] frozen s x) h erefl out hout).
Unshelve.
by move=> l' hl'; fmap_invert hl'.
Qed.

Lemma read_value_state (hd : LosslessCode (kh_dN F)) p q s x h :
  table_state F p q h -> getm (get_heap h (origins_loc F)) x = Some s ->
  forall out, out \in dinsupp (completed_run (read_value F false s x) h) ->
  table_state F p q out.2.
Proof.
move=> hi hx out.
case hm : (getm (get_heap h (map_loc F)) x) => [y|].
- rewrite (read_value_present F false s x h y hm).
  by move=> /in_dunit ->.
- rewrite (lazy_read_missing F hd s x h hm).
  move=> /dinsupp_dlet [y hy hout].
  move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
  rewrite table_state_sample.
  exact: table_invariant_read hi hx.
Qed.

Lemma read_value_invariant (hd : LosslessCode (kh_dN F)) p q s x h :
  state_invariant F p q h -> getm (get_heap h (origins_loc F)) x = Some s ->
  forall out, out \in dinsupp (completed_run (read_value F false s x) h) ->
  state_invariant F p q out.2.
Proof.
move=> [hi [hp [hq hl]]] hx out hout.
have hc := read_value_get false s x h itsr_count_loc out erefl erefl hout.
have hdq := read_value_get false s x h count_loc out erefl erefl hout.
rewrite /state_invariant hc hdq.
have hlog := read_value_get false s x h (itsr_log_loc F) out erefl erefl hout.
have horig := read_value_get false s x h (origins_loc F) out erefl erefl hout.
split.
- exact: (read_value_state hd _ _ _ _ _ hi hx out hout).
- split; first exact hp.
  split; first exact hq.
  move=> z hz; rewrite hlog in hz.
  rewrite horig; exact: hl.
Qed.

Lemma read_hash_registered frozen s x h old :
  getm (get_heap h (origins_loc F)) x = Some old ->
  completed_run (itsr_trace.read_hash F frozen s x) h =
  completed_run (read_value F frozen old x) h.
Proof.
move=> ho; rewrite /itsr_trace.read_hash /register; cbn [bind completed_run].
by rewrite ho.
Qed.

Lemma registered_read_kernel (hd : LosslessCode (kh_dN F)) p q np nq s x h old :
  (np <= p)%nat -> (nq <= q)%nat -> table_state F np nq h ->
  getm (get_heap h (origins_loc F)) x = Some old ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h)
    completed_run (itsr_trace.read_hash F true s x) h') =
  lift_heap (complete_heap F (all_slots p q))
    (completed_run (itsr_trace.read_hash F false s x) h).
Proof.
move=> hp hq hi ho.
rewrite (read_hash_registered false s x h old ho).
transitivity (\dlet_(h' <- complete_heap F (all_slots p q) h)
  completed_run (read_value F true old x) h').
- apply: distr_ext => z; apply: eq_in_dlet => // h' hh z'.
  have he := complete_heap_get F (all_slots p q) h (origins_loc F) erefl h' hh.
  have ho' : getm (get_heap h' (origins_loc F)) x = Some old by rewrite he.
  by rewrite (read_hash_registered true s x h' old ho').
- apply: (complete_heap_read F (all_slots p q) hd old x h (all_slots_unique p q)).
  move=> hm; split.
  + rewrite all_slots_mem.
    apply: slots_before_mono hp hq _.
    exact: hi.2.2.1 x old ho.
  + exact: (table_agrees_missing F _ _ _ _ _ hi.2.1 ho hm).
Qed.

End ReadState.
End itsr_reads.
