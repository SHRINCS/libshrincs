(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_state

    The hidden-row transformation and its collision invariant. Before
    revelation explicit table entries have logged seeds; afterward the
    row is flushed and recorded target outputs stay coherent. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_table heap_erasure.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section State.
Context (T : thf).

Lemma remove_row_get h (l : Location) : l.1 != (row_loc T).1 ->
  get_heap (remm h (row_loc T).1) l = get_heap h l.
Proof. by move=> hn; rewrite /get_heap remmE (negbTE hn). Qed.

Lemma remove_row_put h (l : Location) (v : l) : l.1 != (row_loc T).1 ->
  remm (set_heap h l v) (row_loc T).1 = set_heap (remm h (row_loc T).1) l v.
Proof.
move=> hn.
apply: (erase_heap_put [:: (row_loc T).1]).
by rewrite inE.
Qed.

Lemma remove_row_write h ps :
  remm (set_heap h (row_loc T) ps) (row_loc T).1 = remm h (row_loc T).1.
Proof. apply: (erase_heap_hidden [:: (row_loc T).1]); by rewrite inE. Qed.

Lemma overlay_get h (l : Location) :
  l.1 != (map_loc T).1 -> l.1 != (row_loc T).1 ->
  get_heap (overlay T h) l = get_heap h l.
Proof.
move=> hm hr.
rewrite /overlay.
case: (get_heap h (tcr_pp_loc T)) => [pp|]; rewrite remove_row_get //.
by rewrite get_set_heap_neq.
Qed.

Lemma overlay_map h pp : get_heap h (tcr_pp_loc T) = Some pp ->
  get_heap (overlay T h) (map_loc T) =
  splice T pp (get_heap h (row_loc T)) (get_heap h (map_loc T)).
Proof.
by move=> hp; rewrite /overlay hp remove_row_get // get_set_heap_eq.
Qed.

Lemma overlay_put h (l : Location) (v : l) :
  l.1 != (tcr_pp_loc T).1 -> l.1 != (map_loc T).1 ->
  l.1 != (row_loc T).1 ->
  overlay T (set_heap h l v) = set_heap (overlay T h) l v.
Proof.
move=> hp hm hr.
have hp' : (tcr_pp_loc T).1 != l.1 by rewrite eq_sym.
have hm' : (map_loc T).1 != l.1 by rewrite eq_sym.
have hr' : (row_loc T).1 != l.1 by rewrite eq_sym.
rewrite /overlay !get_set_heap_neq //.
case: (get_heap h (tcr_pp_loc T)) => [pp|].
- rewrite (set_heap_commut h l v (map_loc T) _) //.
  exact: remove_row_put.
- exact: remove_row_put.
Qed.

Lemma overlay_bad h : bad T (overlay T h) = bad T h.
Proof. by rewrite /bad !overlay_get. Qed.

Lemma bad_put h (l : Location) (v : l) :
  l.1 != (tcr_pp_loc T).1 -> l.1 != (seeds_loc T).1 -> l.1 != hit_loc.1 ->
  bad T (set_heap h l v) = bad T h.
Proof.
move=> hp hs hb.
rewrite /bad !get_set_heap_neq //; by rewrite eq_sym.
Qed.

Lemma overlay_insert_row h pp x y : get_heap h (tcr_pp_loc T) = Some pp ->
  overlay T (set_heap h (row_loc T) ((x, y) :: get_heap h (row_loc T))) =
  set_heap (overlay T h) (map_loc T)
    (setm (get_heap (overlay T h) (map_loc T)) ((pp, x.1), x.2) y).
Proof.
move=> hp.
rewrite (overlay_map h pp hp) /overlay get_set_heap_neq // hp
  get_set_heap_eq get_set_heap_neq // splice_cons.
rewrite (set_heap_commut _ (row_loc T) _ (map_loc T) _) //.
rewrite remove_row_write !remove_row_put // set_heap_contract.
by [].
Qed.

Lemma overlay_put_map h pp tab : get_heap h (tcr_pp_loc T) = Some pp ->
  overlay T (set_heap h (map_loc T) tab) =
  remm (set_heap h (map_loc T) (splice T pp (get_heap h (row_loc T)) tab))
    (row_loc T).1.
Proof.
move=> hp.
by rewrite /overlay get_set_heap_neq // hp get_set_heap_eq
  get_set_heap_neq // set_heap_contract.
Qed.

Lemma overlay_insert_other h pp x y : get_heap h (tcr_pp_loc T) = Some pp ->
  x.1.1 != pp ->
  overlay T (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) =
  set_heap (overlay T h) (map_loc T)
    (setm (get_heap (overlay T h) (map_loc T)) x y).
Proof.
move=> hp hx.
rewrite (overlay_put_map h pp _ hp) (overlay_map h pp hp) splice_set_other //.
by rewrite /overlay hp !remove_row_put // set_heap_contract.
Qed.

Lemma overlay_insert_after h pp x y : get_heap h (tcr_pp_loc T) = Some pp ->
  get_heap h (row_loc T) = [::] ->
  overlay T (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) =
  set_heap (overlay T h) (map_loc T)
    (setm (get_heap (overlay T h) (map_loc T)) x y).
Proof.
move=> hp hr.
rewrite (overlay_put_map h pp _ hp) (overlay_map h pp hp) hr !splice_nil.
by rewrite /overlay hp hr splice_nil !remove_row_put // set_heap_contract.
Qed.

Lemma overlay_flush h pp : get_heap h (tcr_pp_loc T) = Some pp ->
  overlay T
    (set_heap (set_heap h (map_loc T)
      (splice T pp (get_heap h (row_loc T)) (get_heap h (map_loc T))))
      (row_loc T) [::]) = overlay T h.
Proof.
move=> hp.
rewrite /overlay get_set_heap_neq // get_set_heap_neq // hp
  get_set_heap_eq splice_nil get_set_heap_neq // get_set_heap_eq.
rewrite (set_heap_commut _ (row_loc T) _ (map_loc T) _) // set_heap_contract.
by rewrite remove_row_write.
Qed.

Record state_inv (C : th_T T -> bool) (h : heap) : Prop := {
  target_reserved : forall t m y,
    getm (get_heap h (targets_loc T)) t = Some (m, y) ->
    C t /\ t \in get_heap h (tcr_tws_loc T);
  record_target : forall j t m,
    getm (get_heap h (tcr_tgts_loc T)) j = Some (t, m) ->
    exists y, getm (get_heap h (targets_loc T)) t = Some (m, y);
  row_class : forall t m y,
    getm (row_table T (get_heap h (row_loc T))) (t, m) = Some y ->
    ~~ C t \/ getm (get_heap h (targets_loc T)) t = Some (m, y);
  target_coherent : forall t m y,
    getm (get_heap h (targets_loc T)) t = Some (m, y) ->
    if get_heap h tcr_rev_loc then
      forall pp, get_heap h (tcr_pp_loc T) = Some pp ->
        getm (get_heap h (map_loc T)) ((pp, t), m) = Some y
    else getm (row_table T (get_heap h (row_loc T))) (t, m) = Some y;
  pre_seeds : get_heap h tcr_rev_loc = false -> forall x y,
    getm (get_heap h (map_loc T)) x = Some y ->
    x.1.1 \in get_heap h (seeds_loc T);
  phase_row : get_heap h tcr_rev_loc = true -> get_heap h (row_loc T) = [::];
  phase_seed : get_heap h tcr_rev_loc = true ->
    isSome (get_heap h (tcr_pp_loc T));
  table_clean : get_heap h tcr_rev_loc = true -> ~~ bad T h -> forall x y,
    getm (get_heap h (map_loc T)) x = Some y ->
    collision T (get_heap h (tcr_pp_loc T)) (get_heap h (targets_loc T)) x y = false
}.

Lemma state_inv_empty C : state_inv C empty_heap.
Proof.
constructor; rewrite ?get_empty_heap /=.
- by move=> t m y; rewrite emptymE.
- by move=> j t m; rewrite emptymE.
- by move=> t m y; rewrite /row_table emptymE.
- by move=> t m y; rewrite emptymE.
- by move=> _ x y; rewrite emptymE.
- by [].
- by [].
- by [].
Qed.

End State.
