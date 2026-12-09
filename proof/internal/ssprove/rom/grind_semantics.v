(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_semantics

    Completed paid reads expose one fresh sample or a cache hit, then
    update the grinding collision flag. Seed revelation and hash-prefix
    bookkeeping reuse the SM-TCR heap operations. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind_shadow grind_state grind_post smtcr_shadow smtcr_state smtcr_invariant
  smtcr_semantics completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state grind_post.
#[local] Open Scope package_scope.

Section Steps.
Context (T : thf) (Mb : choice_type)
  (decode : row_input T -> option (th_T T * Mb)).
Context (hN : LosslessCode (th_dN T)).

Lemma shadow_mark_run h x y :
  completed_run (mark T Mb decode x y) h = dunit (Some tt, mark_heap T Mb decode h x y).
Proof. by []. Qed.

Lemma shadow_paid_read_run h x :
  completed_run (y ← read_hash T x ;; mark T Mb decode x y ;; ret y) h =
  match getm (get_heap h (map_loc T)) x with
  | Some y => dunit (Some y, mark_heap T Mb decode h x y)
  | None => \dlet_(y <- Pr_fst (th_dN T))
      dunit (Some y,
        mark_heap T Mb decode (set_heap h (map_loc T)
          (setm (get_heap h (map_loc T)) x y)) x y)
  end.
Proof.
rewrite /read_hash /rom_read.
cbn [bind completed_run].
case: (getm (get_heap h (map_loc T)) x) => [y|]; first by [].
by rewrite bind_assoc completed_dist_bind.
Qed.

Lemma shadow_paid_read_frame h x out (l : Location) :
  l.1 != (map_loc T).1 -> l.1 != hit_loc.1 ->
  out \in dinsupp (completed_run (y ← read_hash T x ;; mark T Mb decode x y ;; ret y) h) ->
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

Lemma shadow_hash_run q h x :
  completed_run (hash_body T Mb decode q x) h =
  if (get_heap h count_loc < q)%nat then
    completed_run
      (if get_heap h tcr_rev_loc then
        y ← read_hash T x ;; mark T Mb decode x y ;; ret y
       else read_hash T x)
      (hash_heap T h x)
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

Context (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T).

Lemma shadow_paid_read_inv h x out : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = true ->
  out \in dinsupp (completed_run (y ← read_hash T x ;; mark T Mb decode x y ;; ret y) h) ->
  state_inv T Mb C anchor enc decode out.2.
Proof.
move=> hi hr.
rewrite shadow_paid_read_run.
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- move=> /in_dunit -> /=.
  exact: (state_inv_mark T Mb C anchor enc decode h x y hi).
- move=> /dinsupp_dlet [y hy ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: (state_inv_store_mark T Mb C anchor enc decode h x y hi hr he).
Qed.

End Steps.
