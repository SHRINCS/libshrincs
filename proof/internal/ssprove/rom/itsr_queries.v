(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_queries

    Key-only challenges preserve the trace invariant. Their commutation
    with digest-slot completion is a frame property. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_state itsr_slot_kernel itsr_registers itsr_control
  completion completed_invariant completed_kernel smtcr_seed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel itsr_registers itsr_control.
#[local] Open Scope package_scope.

Module itsr_queries.
Section Queries.
Context (F : khf).

Lemma state_challenge_tick p q h :
  (get_heap h itsr_count_loc < p)%nat -> state_invariant F p q h ->
  state_invariant F p q (set_heap h itsr_count_loc (get_heap h itsr_count_loc).+1).
Proof.
move=> hc [hi [hp [hq hl]]].
rewrite /state_invariant get_set_heap_eq get_set_heap_neq //.
split.
- rewrite table_state_put //.
  exact: table_invariant_mono (leqnSn _) (leqnn _) hi.
- split; first exact hc.
  split; first exact hq.
  move=> x; rewrite /log_registered
    (get_set_heap_neq h itsr_count_loc _ (itsr_log_loc F) erefl)
    (get_set_heap_neq h itsr_count_loc _ (origins_loc F) erefl).
  exact: hl.
Qed.

Lemma record_pull_state p q j s :
  completed_preserves (state_invariant F p q) (record_pull j s).
Proof.
move=> h hi out; rewrite /record_pull.
case: s => [b i] /=; case: b; first by move=> /in_dunit ->.
cbn [completed_run]; case: getm => [old|]; first by move=> /in_dunit ->.
move=> /in_dunit -> /=.
exact: state_invariant_put hi.
Qed.

Lemma record_pull_small_valid (I : Interface) j s :
  ValidCode [fmap pulls_loc] I (record_pull j s).
Proof. rewrite /record_pull; ssprove_valid. Qed.

Lemma record_pull_get j s h (l : Location) out :
  l.1 != pulls_loc.1 -> out \in dinsupp (completed_run (record_pull j s) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hl hout.
eapply (completed_frame_get [fmap pulls_loc] l (get_heap h l) _
  (record_pull j s) (record_pull_small_valid [interface] j s) h erefl out hout).
Unshelve.
by move=> l' hl'; fmap_invert hl'.
Qed.

Lemma state_log_append p q h x :
  state_invariant F p q h -> getm (get_heap h (origins_loc F)) x != None ->
  state_invariant F p q (set_heap h (itsr_log_loc F) (rcons (get_heap h (itsr_log_loc F)) x)).
Proof.
move=> [hi [hp [hq hl]]] hx.
rewrite /state_invariant
  (get_set_heap_neq h (itsr_log_loc F) _ itsr_count_loc erefl)
  (get_set_heap_neq h (itsr_log_loc F) _ count_loc erefl)
  table_state_put //.
split; first exact hi.
split; first exact hp.
split; first exact hq.
move=> z; rewrite /log_registered get_set_heap_eq mem_rcons
  (get_set_heap_neq h (itsr_log_loc F) _ (origins_loc F) erefl).
by move=> /orP [/eqP ->|hz]; [exact hx | exact: hl].
Qed.

Definition query_body p (m : kh_M F) : raw_code (kh_K F) :=
  done ← get itsr_done_loc ;; #assert ~~ done ;;
  count ← get itsr_count_loc ;; #assert (count < p)%nat ;;
  #put itsr_count_loc := count.+1 ;;
  k ← kh_dK F ;;
  origin ← register F (challenge_slot count) (k, m) ;;
  record_pull count origin ;;
  log ← get (itsr_log_loc F) ;;
  #put (itsr_log_loc F) := rcons log (k, m) ;; ret k.

Lemma query_resolve (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}) frozen p q b m :
  resolve (trace_game F E parse frozen p q b) (IQUERY, (kh_M F, kh_K F)) m = query_body p m.
Proof. Timeout 60 by rewrite /trace_game /resolve /= coerce_kleisliE. Qed.

Lemma query_small_valid (I : Interface) p m :
  ValidCode [fmap itsr_done_loc; itsr_count_loc; origins_loc F; pulls_loc; itsr_log_loc F] I
    (query_body p m).
Proof. rewrite /query_body /register /record_pull; ssprove_valid. Qed.

Lemma query_kernel js p m h :
  (\dlet_(h' <- complete_heap F js h) completed_run (query_body p m) h') =
  lift_heap (complete_heap F js) (completed_run (query_body p m) h).
Proof.
apply: (complete_heap_frame F js
  [fmap itsr_done_loc; itsr_count_loc; origins_loc F; pulls_loc; itsr_log_loc F]
  _ _ (query_small_valid [interface] p m)).
by move=> l hl; fmap_invert hl.
Qed.

Lemma query_state p q m : completed_preserves (state_invariant F p q) (query_body p m).
Proof.
move=> h hi out; rewrite /query_body; cbn [completed_run].
rewrite completed_assert; case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
cbn [completed_run]; rewrite completed_assert.
case hc : (get_heap h itsr_count_loc < p)%nat; last by move=> /in_dunit ->.
cbn [completed_run].
have htick := state_challenge_tick p q h hc hi.
set h0 := set_heap h itsr_count_loc (get_heap h itsr_count_loc).+1 in htick *.
move=> /completed_dist_support [->|[k hout]]; first exact htick.
move: hout; rewrite completed_run_bind => /dinsupp_dlet [[[old|] h1] hreg htail].
2: by have := register_total F _ _ h0 (None, h1) hreg.
have ht0 : table_state F (get_heap h itsr_count_loc) (get_heap h count_loc) h0.
{ rewrite /h0 table_state_put //; exact hi.1. }
have hf : ~~ slots_before (get_heap h itsr_count_loc) (get_heap h count_loc)
  (challenge_slot (get_heap h itsr_count_loc)) by rewrite /slots_before /challenge_slot /= ltnn.
have hs : slots_before (get_heap h itsr_count_loc).+1 (get_heap h count_loc)
  (challenge_slot (get_heap h itsr_count_loc)) by rewrite /slots_before /challenge_slot /= ltnSn.
have [ht1 hx] := register_state F _ _ _ _ _ _ _ (leqnSn _) (leqnn _) ht0 hf hs old h1 hreg.
have hc1 := register_get F _ _ h0 itsr_count_loc (Some old, h1) erefl hreg.
have hc2 := register_get F _ _ h0 count_loc (Some old, h1) erefl hreg.
have hl1 := register_log F _ _ h0 (Some old, h1) htick.2.2.2 hreg.
have hi1 : state_invariant F p q h1.
{ rewrite /state_invariant hc1 hc2 /h0 get_set_heap_eq get_set_heap_neq //.
  split; first exact ht1.
  split; first exact hc.
  split; [exact hi.2.2.1 | exact hl1]. }
move: htail; rewrite -in_dinsupp completed_run_bind => /dinsupp_dlet [[[u|] h2] hpull htail].
- have hi2 := record_pull_state p q _ _ h1 hi1 (Some u, h2) hpull.
  have he := record_pull_get _ _ h1 (origins_loc F) (Some u, h2) erefl hpull.
  move: htail; rewrite -in_dinsupp => /in_dunit -> /=.
  apply: state_log_append hi2 _.
  by rewrite he hx.
- have hi2 := record_pull_state p q _ _ h1 hi1 (None, h2) hpull.
  move: htail; rewrite -in_dinsupp => /in_dunit -> /=.
  exact hi2.
Qed.

End Queries.
End itsr_queries.
