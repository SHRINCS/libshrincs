(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_state

    Overlay the private FQUERY row on the adversary's random-function
    table. Until HASH names the hidden key, the two tables are disjoint.
    The transcript invariant accounts for every assigned table entry. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle prf prf_shadow smud_shadow.

Import PackageNotation games.prf prf_rom prf_shadow.
#[local] Open Scope package_scope.

Section State.
Context (F : khf) (key : kh_K F).

Definition prf_plants (h : heap) : seq (hash_input F × kh_N F) :=
  [seq ((key, p.1), p.2) | p <- get_heap h (plants_loc F)].

Definition prf_overlay (h : heap) : heap :=
  set_heap h (map_loc F)
    (plant_table (hash_input F) (kh_N F) (prf_plants h)
      (get_heap h (map_loc F))).

Definition prf_bad (h : heap) : bool := key \in get_heap h (queries_loc F).

Definition prf_inv (h : heap) : Prop :=
  get_heap h (prf_k_loc F) = Some key /\
  (forall pl, pl \in get_heap h (plants_loc F) ->
    pl.1 \in get_heap h (prf_qs_loc F)) /\
  (forall x y, getm (get_heap h (map_loc F)) x = Some y ->
    x.1 \in get_heap h (queries_loc F)).

Lemma prf_overlay_get h (l : Location) :
  l.1 != (map_loc F).1 -> get_heap (prf_overlay h) l = get_heap h l.
Proof. move=> hl; by rewrite /prf_overlay get_set_heap_neq // eq_sym. Qed.

Lemma prf_overlay_map h :
  get_heap (prf_overlay h) (map_loc F) =
    plant_table (hash_input F) (kh_N F) (prf_plants h)
      (get_heap h (map_loc F)).
Proof. by rewrite /prf_overlay get_set_heap_eq. Qed.

Lemma prf_overlay_put h (l : Location) (v : l) :
  l.1 != (map_loc F).1 -> l.1 != (plants_loc F).1 ->
  prf_overlay (set_heap h l v) = set_heap (prf_overlay h) l v.
Proof.
move=> hm hp.
rewrite /prf_overlay /prf_plants !get_set_heap_neq //; try by rewrite eq_sym.
exact: set_heap_commut.
Qed.

Lemma prf_overlay_put_map h tab :
  prf_overlay (set_heap h (map_loc F) tab) =
  set_heap h (map_loc F)
    (plant_table (hash_input F) (kh_N F) (prf_plants h) tab).
Proof.
by rewrite /prf_overlay /prf_plants get_set_heap_eq get_set_heap_neq //
  set_heap_contract.
Qed.

Lemma prf_overlay_bad h : prf_bad (prf_overlay h) = prf_bad h.
Proof. by rewrite /prf_bad prf_overlay_get. Qed.

Lemma prf_bad_put h (l : Location) (v : l) :
  l.1 != (queries_loc F).1 -> prf_bad (set_heap h l v) = prf_bad h.
Proof. move=> hl; by rewrite /prf_bad get_set_heap_neq // eq_sym. Qed.

Lemma prf_overlay_insert_map h x y :
  x \notin [seq p.1 | p <- prf_plants h] ->
  prf_overlay (set_heap h (map_loc F) (setm (get_heap h (map_loc F)) x y)) =
  set_heap (prf_overlay h) (map_loc F)
    (setm (get_heap (prf_overlay h) (map_loc F)) x y).
Proof.
move=> hx.
rewrite prf_overlay_put_map /prf_overlay get_set_heap_eq set_heap_contract.
by rewrite plant_table_set.
Qed.

Lemma prf_overlay_insert_plant h (pl : kh_M F × kh_N F) :
  prf_overlay (set_heap h (plants_loc F) (pl :: get_heap h (plants_loc F))) =
  set_heap
    (set_heap (prf_overlay h) (map_loc F)
      (setm (get_heap (prf_overlay h) (map_loc F)) (key, pl.1) pl.2))
    (plants_loc F) (pl :: get_heap h (plants_loc F)).
Proof.
rewrite /prf_overlay /prf_plants !get_set_heap_eq !get_set_heap_neq //.
rewrite /= set_heap_contract.
exact: set_heap_commut.
Qed.

Lemma prf_other_key h x : x.1 != key ->
  x \notin [seq p.1 | p <- prf_plants h].
Proof.
move=> hx.
apply/negP => /mapP [pl hpl he].
move: hpl; rewrite /prf_plants => /mapP [pl' _ hp].
subst pl.
have he' : x.1 = key := congr1 (fun z : hash_input F => z.1) he.
by move: hx; rewrite he' eqxx.
Qed.

Lemma prf_fresh_message h m : prf_inv h ->
  m \notin get_heap h (prf_qs_loc F) ->
  (key, m) \notin [seq p.1 | p <- prf_plants h].
Proof.
move=> [_ [hp _]] hm.
apply/negP => /mapP [pl hpl he].
move: hpl; rewrite /prf_plants => /mapP [pl' hpl' hpl].
subst pl.
have he' : m = pl'.1 := congr1 (fun z : hash_input F => z.2) he.
by move: hm; rewrite he' (hp pl' hpl').
Qed.

Lemma prf_unqueried h m : prf_inv h -> ~~ prf_bad h ->
  getm (get_heap h (map_loc F)) (key, m) = None.
Proof.
move=> [_ [_ hq]] hb.
case he: (getm _ _) => [y|] //.
have := hq (key, m) y he.
by rewrite /prf_bad in hb; rewrite (negbTE hb).
Qed.

Lemma prf_inv_put h (l : Location) (v : l) :
  l.1 != (prf_k_loc F).1 -> l.1 != (prf_qs_loc F).1 ->
  l.1 != (map_loc F).1 -> l.1 != (plants_loc F).1 ->
  l.1 != (queries_loc F).1 ->
  prf_inv h -> prf_inv (set_heap h l v).
Proof.
move=> hk hm ht hp hq.
by rewrite /prf_inv !get_set_heap_neq // eq_sym.
Qed.

Lemma prf_inv_reserve h m : prf_inv h ->
  prf_inv (set_heap h (prf_qs_loc F) (rcons (get_heap h (prf_qs_loc F)) m)).
Proof.
move=> [hk [hp hq]].
rewrite /prf_inv get_set_heap_eq !get_set_heap_neq //.
split => //; split => // pl hpl.
by rewrite mem_rcons inE (hp pl hpl) orbT.
Qed.

Lemma prf_inv_plant h (pl : kh_M F × kh_N F) : prf_inv h ->
  pl.1 \in get_heap h (prf_qs_loc F) ->
  prf_inv (set_heap h (plants_loc F) (pl :: get_heap h (plants_loc F))).
Proof.
move=> [hk [hp hq]] hm.
rewrite /prf_inv get_set_heap_eq !get_set_heap_neq //.
split => //; split => // pl'.
rewrite in_cons => /orP [/eqP ->|hpl]; first exact: hm.
exact: hp.
Qed.

Lemma prf_inv_query h k : prf_inv h ->
  prf_inv (set_heap h (queries_loc F) (k :: get_heap h (queries_loc F))).
Proof.
move=> [hk [hp hq]].
rewrite /prf_inv get_set_heap_eq !get_set_heap_neq //.
split => //; split => // x y hy.
by rewrite in_cons (hq x y hy) orbT.
Qed.

Lemma prf_inv_map h x y : prf_inv h ->
  x.1 \in get_heap h (queries_loc F) ->
  prf_inv (set_heap h (map_loc F) (setm (get_heap h (map_loc F)) x y)).
Proof.
move=> [hk [hp hq]] hx.
rewrite /prf_inv get_set_heap_eq !get_set_heap_neq //.
split => //; split => // z v.
rewrite setmE.
case: (z =P x) => [->|hz]; first by move=> _.
exact: hq.
Qed.

End State.
