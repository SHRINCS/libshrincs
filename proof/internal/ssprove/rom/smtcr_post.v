(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_post

    After revelation targets are frozen. A new table entry either avoids
    its target output or sets the collision flag before the next action. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_state smtcr_invariant.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Post.
Context (T : thf) (C : th_T T -> bool).

Lemma state_inv_post_table h x y : state_inv T C h ->
  get_heap h tcr_rev_loc = true -> getm (get_heap h (map_loc T)) x = None ->
  (~~ bad T h ->
    collision T (get_heap h (tcr_pp_loc T)) (get_heap h (targets_loc T)) x y = false) ->
  state_inv T C (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)).
Proof.
move=> [hres hrec hrow hco hpre hphase hseed hclean] hr hx hn.
constructor; tcr_heap; rewrite ?hr.
- exact: hres.
- exact: hrec.
- exact: hrow.
- move=> t m z ht pp hp.
  have hz := hco t m z ht.
  rewrite hr in hz.
  have hz' := hz pp hp.
  rewrite setmE.
  case: eqP => [he|_]; last exact: hz'.
  by move: hx; rewrite -he hz'.
- by [].
- move=> _; exact: hphase hr.
- move=> _; exact: hseed hr.
- move=> _ hb x' y'.
  rewrite bad_put // in hb.
  rewrite setmE.
  case: eqP => [-> [<-]|_ hy']; first exact: hn hb.
  exact: hclean hr hb x' y' hy'.
Qed.

Definition mark_heap h x y :=
  set_heap h hit_loc
    (get_heap h hit_loc ||
      collision T (get_heap h (tcr_pp_loc T)) (get_heap h (targets_loc T)) x y)%bool.

Lemma state_inv_mark h x y : state_inv T C h -> state_inv T C (mark_heap h x y).
Proof.
move=> hi.
apply: state_inv_hit hi.
by move=> hb; rewrite hb.
Qed.

Lemma mark_store_commute h x y tab :
  mark_heap (set_heap h (map_loc T) tab) x y =
  set_heap (mark_heap h x y) (map_loc T) tab.
Proof.
rewrite /mark_heap !get_set_heap_neq //.
exact: set_heap_commut.
Qed.

Lemma state_inv_store_mark h x y : state_inv T C h ->
  get_heap h tcr_rev_loc = true -> getm (get_heap h (map_loc T)) x = None ->
  state_inv T C
    (mark_heap (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y).
Proof.
move=> hi hr hx.
rewrite mark_store_commute.
have hm := state_inv_mark h x y hi.
have he : get_heap (mark_heap h x y) (map_loc T) = get_heap h (map_loc T).
{ by rewrite /mark_heap get_set_heap_neq. }
rewrite -he.
apply: state_inv_post_table => //.
- by rewrite /mark_heap get_set_heap_neq.
- by rewrite he.
- move=> hb.
  rewrite /mark_heap !get_set_heap_neq //.
  apply/negbTE.
  move: hb; rewrite /bad /mark_heap; tcr_heap.
  by move/norP => [/norP [_ hc] _].
Qed.

Lemma recorded_output h j t m : state_inv T C h ->
  get_heap h tcr_rev_loc = true ->
  getm (get_heap h (tcr_tgts_loc T)) j = Some (t, m) ->
  exists y, getm (get_heap h (targets_loc T)) t = Some (m, y) /\
    forall pp, get_heap h (tcr_pp_loc T) = Some pp ->
      getm (get_heap h (map_loc T)) ((pp, t), m) = Some y.
Proof.
move=> hi hr ht.
have [y hy] := record_target T C h hi j t m ht.
exists y; split => //.
by move: (target_coherent T C h hi t m y hy); rewrite hr.
Qed.

Lemma recorded_check_false h pp j t m0 m y y0 : state_inv T C h ->
  get_heap h tcr_rev_loc = true -> get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (tcr_tgts_loc T)) j = Some (t, m0) ->
  getm (get_heap h (map_loc T)) ((pp, t), m) = Some y ->
  getm (get_heap h (map_loc T)) ((pp, t), m0) = Some y0 -> ~~ bad T h ->
  ((m != m0) && (y == y0)) = false.
Proof.
move=> hi hr hp ht hy hy0 hb.
have [z [hz hc]] := recorded_output h j t m0 hi hr ht.
have he : z = y0 by move: (hc pp hp); rewrite hy0 => -[->].
subst z.
have hn := table_clean T C h hi hr hb ((pp, t), m) y hy.
by move: hn; rewrite /collision hp hz /= eqxx.
Qed.

End Post.
