(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_semantics

    Completed oracle steps expose the fresh sample and final heap while
    retaining the heaps of refused calls. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_post
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Steps.
Context (T : thf) (C : th_T T -> bool).
Context (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T)).

Lemma shadow_query_run p h t m : state_inv T C h -> C t ->
  get_heap h tcr_rev_loc = false ->
  (size (get_heap h (tcr_tws_loc T)) < p)%nat ->
  t \notin get_heap h (tcr_tws_loc T) ->
  completed_run (query_body T C p false t m) h =
  \dlet_(y <- Pr_fst (th_dN T)) dunit (Some y, query_heap T h t m y).
Proof.
move=> hi hc hr hp ht.
rewrite /query_body completed_assert hc.
cbn [completed_run].
rewrite hr completed_assert /=.
rewrite completed_assert hp completed_assert ht.
cbn [completed_run].
rewrite /read_row.
cbn [completed_run].
tcr_heap.
rewrite (row_fresh T C h t m hi hc ht).
rewrite bind_assoc completed_dist_bind //.
apply: eq_dlet => y.
cbn [bind completed_run].
tcr_heap.
by [].
Qed.

Lemma shadow_mark_run h x y :
  completed_run (mark T x y) h = dunit (Some tt, mark_heap T h x y).
Proof. by []. Qed.

Lemma shadow_paid_read_run h x :
  completed_run (y ← read_hash T x ;; mark T x y ;; ret y) h =
  match getm (get_heap h (map_loc T)) x with
  | Some y => dunit (Some y, mark_heap T h x y)
  | None => \dlet_(y <- Pr_fst (th_dN T))
      dunit (Some y,
        mark_heap T (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y)
  end.
Proof.
rewrite /read_hash /rom_read.
cbn [bind completed_run].
case: (getm (get_heap h (map_loc T)) x) => [y|]; first by [].
by rewrite bind_assoc completed_dist_bind.
Qed.

Lemma shadow_reveal_run h :
  completed_run
    (pp ← get_pp T ;; flush T false pp ;;
      #put tcr_rev_loc := true ;; ret pp) h =
  match get_heap h (tcr_pp_loc T) with
  | Some pp => dunit (Some pp, reveal_heap T h pp)
  | None => \dlet_(pp <- Pr_fst (th_dPP T))
      dunit (Some pp, reveal_heap T (set_heap h (tcr_pp_loc T) (Some pp)) pp)
  end.
Proof.
rewrite /get_pp.
cbn [bind completed_run].
case: (get_heap h (tcr_pp_loc T)) => [pp|]; first by [].
by rewrite bind_assoc completed_dist_bind.
Qed.

Lemma shadow_paid_read_inv h x out : state_inv T C h ->
  get_heap h tcr_rev_loc = true ->
  out \in dinsupp (completed_run (y ← read_hash T x ;; mark T x y ;; ret y) h) ->
  state_inv T C out.2.
Proof.
move=> hi hr.
rewrite shadow_paid_read_run.
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- move=> /in_dunit -> /=.
  exact: (state_inv_mark T C h x y hi).
- move=> /dinsupp_dlet [y hy ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: (state_inv_store_mark T C h x y hi hr he).
Qed.

Lemma shadow_paid_read_frame h x out (l : Location) :
  l.1 != (map_loc T).1 -> l.1 != hit_loc.1 ->
  out \in dinsupp (completed_run (y ← read_hash T x ;; mark T x y ;; ret y) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hm hb.
rewrite shadow_paid_read_run.
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- move=> /in_dunit -> /=.
  by rewrite /mark_heap get_set_heap_neq.
- move=> /dinsupp_dlet [y hy ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  by rewrite /mark_heap get_set_heap_neq // get_set_heap_neq.
Qed.

Definition hash_heap h (x : hash_input T) :=
  set_heap (set_heap h count_loc (get_heap h count_loc).+1)
    (seeds_loc T)
    (if get_heap h tcr_rev_loc then get_heap h (seeds_loc T)
     else x.1.1 :: get_heap h (seeds_loc T)).

Lemma shadow_hash_run q h x :
  completed_run (hash_body T q x) h =
  if (get_heap h count_loc < q)%nat then
    completed_run
      (if get_heap h tcr_rev_loc then
        y ← read_hash T x ;; mark T x y ;; ret y
       else read_hash T x)
      (hash_heap h x)
  else dunit (None, h).

Proof.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case: (get_heap h count_loc < q)%nat.
- rewrite probability.assertD_true.
  cbn [bind completed_run].
  tcr_heap.
  rewrite /hash_heap.
  case: (get_heap h tcr_rev_loc) => //.
  by rewrite bind_ret.
- by rewrite probability.assertD_false completed_bind_fail.
Qed.

End Steps.
