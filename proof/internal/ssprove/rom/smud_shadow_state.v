(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_shadow_state

    The real table is the ideal table with hidden challenge entries
    inserted. Outside those entries, lookup and insertion commute with
    this transformation. Plant tweaks are reserved, and class entries
    in the ideal table have been charged and logged by HASH. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow.
#[local] Open Scope package_scope.

Section State.
Context (T : thf).

Lemma overlay_get h (l : Location) :
  l.1 != (map_loc T).1 -> get_heap (overlay T h) l = get_heap h l.
Proof.
move=> hl.
by rewrite /overlay get_set_heap_neq // eq_sym.
Qed.

Lemma overlay_get_map h :
  get_heap (overlay T h) (map_loc T) =
    plant_table (hash_input T) (th_N T)
      (get_heap h (plants_loc T)) (get_heap h (map_loc T)).
Proof. by rewrite /overlay get_set_heap_eq. Qed.

Lemma overlay_put h (l : Location) (v : l) :
  l.1 != (map_loc T).1 -> l.1 != (plants_loc T).1 ->
  overlay T (set_heap h l v) = set_heap (overlay T h) l v.
Proof.
move=> hm hp.
rewrite /overlay !get_set_heap_neq //; try by rewrite eq_sym.
apply: set_heap_commut.
exact: hm.
Qed.

Lemma overlay_put_map h m :
  overlay T (set_heap h (map_loc T) m) =
  set_heap h (map_loc T)
    (plant_table (hash_input T) (th_N T) (get_heap h (plants_loc T)) m).
Proof.
by rewrite /overlay get_set_heap_eq get_set_heap_neq // set_heap_contract.
Qed.

Lemma overlay_bad h : bad T (overlay T h) = bad T h.
Proof. by rewrite /bad !overlay_get. Qed.

Lemma bad_put h (l : Location) (v : l) :
  l.1 != (plants_loc T).1 -> l.1 != (queries_loc T).1 ->
  bad T (set_heap h l v) = bad T h.
Proof.
move=> hp hq.
by rewrite /bad !get_set_heap_neq // eq_sym.
Qed.

Lemma overlay_insert_map h x y :
  x \notin [seq p.1 | p <- get_heap h (plants_loc T)] ->
  overlay T (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) =
  set_heap (overlay T h) (map_loc T)
    (setm (get_heap (overlay T h) (map_loc T)) x y).
Proof.
move=> hx.
rewrite overlay_put_map /overlay get_set_heap_eq set_heap_contract.
by rewrite plant_table_set.
Qed.

Lemma overlay_insert_plant h (pl : plant T) :
  overlay T (set_heap h (plants_loc T) (pl :: get_heap h (plants_loc T))) =
  set_heap
    (set_heap (overlay T h) (map_loc T)
      (setm (get_heap (overlay T h) (map_loc T)) pl.1 pl.2))
    (plants_loc T) (pl :: get_heap h (plants_loc T)).
Proof.
rewrite /overlay !get_set_heap_eq !get_set_heap_neq //.
rewrite plant_table_cons set_heap_contract.
exact: set_heap_commut.
Qed.

Definition shadow_inv (C : th_T T -> bool) (h : heap) : Prop :=
  (forall pl, pl \in get_heap h (plants_loc T) ->
    pl.1.1.2 \in get_heap h (ud_tws_loc T) /\ C pl.1.1.2) /\
  (forall x y, getm (get_heap h (map_loc T)) x = Some y ->
    C x.1.2 -> project_input T x \in get_heap h (queries_loc T)).

Lemma shadow_inv_empty C : shadow_inv C empty_heap.
Proof.
split.
- by move=> pl; rewrite in_nil.
- by move=> x y; rewrite emptymE.
Qed.

Lemma shadow_fresh_target C h t pp x :
  shadow_inv C h -> t \notin get_heap h (ud_tws_loc T) ->
  ((pp, t), x) \notin [seq pl.1 | pl <- get_heap h (plants_loc T)].
Proof.
move=> [hp _] ht.
apply/negP => /mapP [pl hpl he].
have [hpt _] := hp pl hpl.
move: ht.
have ht' : t = pl.1.1.2 := congr1 (fun k : hash_input T => k.1.2) he.
by rewrite ht' hpt.
Qed.

Lemma shadow_outside_class C h (x : hash_input T) :
  shadow_inv C h -> ~~ C x.1.2 ->
  x \notin [seq pl.1 | pl <- get_heap h (plants_loc T)].
Proof.
move=> [hp _] hx.
apply/negP => /mapP [pl hpl he].
have [_ hc] := hp pl hpl.
by move: hx; rewrite he hc.
Qed.

Lemma shadow_unqueried C h (x : hash_input T) :
  shadow_inv C h -> C x.1.2 ->
  project_input T x \notin get_heap h (queries_loc T) ->
  getm (get_heap h (map_loc T)) x = None.
Proof.
move=> [_ hq] hc hx.
case he: (getm (get_heap h (map_loc T)) x) => [y|] //.
have := hq x y he hc.
by rewrite (negbTE hx).
Qed.

End State.
