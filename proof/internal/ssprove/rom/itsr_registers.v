(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_registers

    Fresh slot reservation preserves the table invariant. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle itsr itsr_trace itsr_table itsr_state itsr_slot_kernel itsr_reads
  completion completed_invariant completed_kernel heap_erasure smtcr_seed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel itsr_reads.
#[local] Open Scope package_scope.

Module itsr_registers.
Section Registers.
Context (F : khf).

Lemma register_run s x h :
  completed_run (register F s x) h =
  match getm (get_heap h (origins_loc F)) x with
  | Some old => dunit (Some old, h)
  | None => dunit (Some s, set_heap h (origins_loc F)
      (setm (get_heap h (origins_loc F)) x s))
  end.
Proof. by rewrite /register; cbn [completed_run]; case: getm. Qed.

Lemma table_state_origin p q h origins :
  table_state F p q (set_heap h (origins_loc F) origins) =
  table_invariant F p q origins (get_heap h (tape_loc F)) (get_heap h (map_loc F)).
Proof.
rewrite /table_state get_set_heap_eq.
by rewrite (get_set_heap_neq h (origins_loc F) origins (tape_loc F) erefl)
  (get_set_heap_neq h (origins_loc F) origins (map_loc F) erefl).
Qed.

Lemma register_state p q p' q' s x h :
  (p <= p')%nat -> (q <= q')%nat -> table_state F p q h ->
  ~~ slots_before p q s -> slots_before p' q' s ->
  forall old h', (Some old, h') \in dinsupp (completed_run (register F s x) h) ->
  table_state F p' q' h' /\ getm (get_heap h' (origins_loc F)) x = Some old.
Proof.
move=> hp hq hi hf hs old h'; rewrite register_run.
case hx : (getm (get_heap h (origins_loc F)) x) => [t|].
- move=> /in_dunit he; injection he as he1 he2.
  subst old h'; split; last exact hx.
  exact: table_invariant_mono hp hq hi.
- move=> /in_dunit he; injection he as he1 he2.
  subst old h'; split.
  + rewrite table_state_origin.
    exact: table_invariant_register hp hq hi hf hs hx.
  + by rewrite get_set_heap_eq setmE eqxx.
Qed.

Lemma register_small_valid (I : Interface) s x :
  ValidCode [fmap origins_loc F] I (register F s x).
Proof. rewrite /register; ssprove_valid. Qed.

Lemma register_get s x h (l : Location) out :
  l.1 != (origins_loc F).1 ->
  out \in dinsupp (completed_run (register F s x) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hl hout.
eapply (completed_frame_get [fmap origins_loc F] l (get_heap h l)
  _ (register F s x) (register_small_valid [interface] s x) h erefl out hout).
Unshelve.
by move=> l' hl'; fmap_invert hl'.
Qed.

Lemma register_total s x h out :
  out \in dinsupp (completed_run (register F s x) h) -> isSome out.1.
Proof.
rewrite register_run.
case: (getm (get_heap h (origins_loc F)) x) => [old|]; by move=> /in_dunit ->.
Qed.

Lemma register_kernel js s x h :
  (\dlet_(h' <- complete_heap F js h) completed_run (register F s x) h') =
  lift_heap (complete_heap F js) (completed_run (register F s x) h).
Proof.
apply: (complete_heap_frame F js [fmap origins_loc F] _ _
  (register_small_valid [interface] s x)).
by move=> l hl; fmap_invert hl.
Qed.

Lemma new_read_kernel (hd : LosslessCode (kh_dN F)) p q np nq np' nq' s x h :
  (np <= np')%nat -> (nq <= nq')%nat -> (np' <= p)%nat -> (nq' <= q)%nat ->
  table_state F np nq h -> ~~ slots_before np nq s -> slots_before np' nq' s ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h)
    completed_run (itsr_trace.read_hash F true s x) h') =
  lift_heap (complete_heap F (all_slots p q))
    (completed_run (itsr_trace.read_hash F false s x) h).
Proof.
move=> hnp hnq hp hq hi hf hs; rewrite /itsr_trace.read_hash.
apply: itsr_kernel_bind_support (register_kernel _ _ _ _) _.
move=> old h' hout.
have [hi' hx] := register_state np nq np' nq' s x h hnp hnq hi hf hs old h' hout.
apply: (complete_heap_read F (all_slots p q) hd old x h' (all_slots_unique p q)).
move=> hm; split.
- rewrite all_slots_mem; apply: slots_before_mono hp hq _.
  exact: hi'.2.2.1 x old hx.
- exact: (table_agrees_missing F _ _ _ _ _ hi'.2.1 hx hm).
Qed.

Lemma new_read_state (hd : LosslessCode (kh_dN F)) p q p' q' s x h :
  (p <= p')%nat -> (q <= q')%nat -> table_state F p q h ->
  ~~ slots_before p q s -> slots_before p' q' s ->
  forall out, out \in dinsupp (completed_run (itsr_trace.read_hash F false s x) h) ->
  table_state F p' q' out.2.
Proof.
move=> hp hq hi hf hs out; rewrite /itsr_trace.read_hash completed_run_bind.
move=> /dinsupp_dlet [[[old|] h'] hout htail].
- have [hi' hx] := register_state p q p' q' s x h hp hq hi hf hs old h' hout.
  apply: (read_value_state F hd _ _ _ _ _ hi' hx out).
  by rewrite in_dinsupp.
- have := register_total s x h (None, h') hout; by [].
Qed.

Lemma register_log s x h out :
  log_registered F h ->
  out \in dinsupp (completed_run (register F s x) h) -> log_registered F out.2.
Proof.
move=> hl; rewrite register_run.
case hx : (getm (get_heap h (origins_loc F)) x) => [old|].
- by move=> /in_dunit ->.
- move=> /in_dunit -> /= z.
  rewrite (get_set_heap_neq h (origins_loc F)
    (setm (get_heap h (origins_loc F)) x s) (itsr_log_loc F) erefl).
  move=> hz; rewrite get_set_heap_eq setmE.
  case: (z == x); first by [].
  exact: hl.
Qed.

Lemma read_value_log frozen s x h out :
  log_registered F h ->
  out \in dinsupp (completed_run (read_value F frozen s x) h) -> log_registered F out.2.
Proof.
move=> hl hout z.
rewrite (read_value_get F frozen s x h (itsr_log_loc F) out erefl erefl hout)
  (read_value_get F frozen s x h (origins_loc F) out erefl erefl hout).
exact: hl.
Qed.

Lemma read_hash_log frozen s x :
  completed_preserves (log_registered F) (itsr_trace.read_hash F frozen s x).
Proof.
rewrite /itsr_trace.read_hash.
apply: completed_preserves_bind.
- move=> h hl out; exact: register_log hl.
- move=> old h hl out; exact: read_value_log hl.
Qed.

Lemma read_hash_small_valid (I : Interface) frozen s x :
  ValidCode [fmap map_loc F; tape_loc F; origins_loc F] I
    (itsr_trace.read_hash F frozen s x).
Proof. rewrite /itsr_trace.read_hash /register /read_value; ssprove_valid. Qed.

Lemma read_hash_get frozen s x h (l : Location) out :
  l.1 != (map_loc F).1 -> l.1 != (tape_loc F).1 -> l.1 != (origins_loc F).1 ->
  out \in dinsupp (completed_run (itsr_trace.read_hash F frozen s x) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hm ht ho hout.
eapply (completed_frame_get [fmap map_loc F; tape_loc F; origins_loc F] l (get_heap h l)
  _ (itsr_trace.read_hash F frozen s x)
  (read_hash_small_valid [interface] frozen s x) h erefl out hout).
Unshelve.
by move=> l' hl'; fmap_invert hl'.
Qed.

End Registers.
End itsr_registers.
