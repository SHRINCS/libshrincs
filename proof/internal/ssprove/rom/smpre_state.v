(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_state

    The hidden-input overlay leaves cached target images and the
    image-hit flag unchanged. Target admission places every target in
    the static class, so a successful CHECK is recorded by the flag. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_invariant
  smpre smpre_cached smpre_shadow completion completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smud_shadow smpre_rom smpre_cached smpre_shadow.
#[local] Open Scope package_scope.

Section State.
Context (T : thf) (C : th_T T -> bool).

Definition smpre_targets_valid (h : heap) : Prop :=
  forall j t y, getm (get_heap h (targets_loc T)) j = Some (t, y) -> C t.

Definition smpre_inv (h : heap) := shadow_inv T C h /\ smpre_targets_valid h.

Lemma smpre_inv_put h (l : Location) (v : l) :
  l.1 != (map_loc T).1 -> l.1 != (plants_loc T).1 ->
  l.1 != (queries_loc T).1 -> l.1 != (ud_tws_loc T).1 ->
  l.1 != (targets_loc T).1 -> smpre_inv h -> smpre_inv (set_heap h l v).
Proof.
move=> hm hp hq ht hg [hi hgts].
split; first exact: shadow_inv_put hi.
by rewrite /smpre_targets_valid get_set_heap_neq // eq_sym.
Qed.

Lemma smpre_targets_put h (l : Location) (v : l) :
  l.1 != (targets_loc T).1 ->
  smpre_targets_valid h -> smpre_targets_valid (set_heap h l v).
Proof. move=> hl; by rewrite /smpre_targets_valid get_set_heap_neq // eq_sym. Qed.

Lemma smpre_inv_target h j t y :
  smpre_inv h -> C t ->
  smpre_inv (set_heap h (targets_loc T) (setm (get_heap h (targets_loc T)) j (t, y))).
Proof.
move=> [hi hg] hc.
split; first by apply: shadow_inv_put.
move=> k t' y'.
rewrite get_set_heap_eq setmE.
case: eqP => [_ [<- _]|_ he]; first exact: hc.
exact: hg he.
Qed.

Lemma smpre_overlay_bad h : bad T (overlay T h) = bad T h.
Proof. by rewrite /bad overlay_bad overlay_get. Qed.

Lemma smpre_bad_put h (l : Location) (v : l) :
  l.1 != (plants_loc T).1 -> l.1 != (queries_loc T).1 ->
  l.1 != image_loc.1 -> bad T (set_heap h l v) = bad T h.
Proof.
move=> hp hq hf.
by rewrite /bad bad_put // get_set_heap_neq // eq_sym.
Qed.

Lemma smpre_bad_mark h b : bad T h ->
  bad T (set_heap h image_loc (get_heap h image_loc || b)%B).
Proof.
rewrite /bad bad_put // get_set_heap_eq.
by case: (smud_shadow.bad T h); case: (get_heap h image_loc); case: b.
Qed.

Lemma smpre_image_hit tgts j t y : getm tgts j = Some (t, y) ->
  image_hit T tgts t y.
Proof.
move=> hj.
apply/hasP; exists j.
- by rewrite mem_domm hj.
- by rewrite /= hj eqxx.
Qed.

Definition smpre_record_heap (h : heap) (x : hash_input T) (y : th_N T) : heap :=
  if C x.1.2 then
    set_heap (set_heap h (outputs_loc T) ((x.1.2, y) :: get_heap h (outputs_loc T)))
      image_loc (get_heap h image_loc || image_hit T (get_heap h (targets_loc T)) x.1.2 y)%B
  else h.

Lemma smpre_record_run h x y :
  completed_run (record T C x y) h = dunit (Some y, smpre_record_heap h x y).
Proof.
rewrite /record /mark /smpre_record_heap.
case: (C x.1.2) => //=.
by rewrite !get_set_heap_neq.
Qed.

Definition smpre_cache (j : nat) (t : th_T T) (y : th_N T) : raw_code (th_N T) :=
  tgts ← get (targets_loc T) ;;
  #put (targets_loc T) := setm tgts j (t, y) ;;
  outs ← get (outputs_loc T) ;;
  mark ((t, y) \in outs) ;;
  ret y.

Definition smpre_cache_heap (h : heap) j t y : heap :=
  set_heap (set_heap h (targets_loc T) (setm (get_heap h (targets_loc T)) j (t, y)))
    image_loc (get_heap h image_loc || ((t, y) \in get_heap h (outputs_loc T)))%B.

Lemma smpre_cache_run h j t y :
  completed_run (smpre_cache j t y) h = dunit (Some y, smpre_cache_heap h j t y).
Proof.
rewrite /smpre_cache /mark /smpre_cache_heap /=.
by rewrite !get_set_heap_neq.
Qed.

Lemma smpre_overlay_record h x y :
  overlay T (smpre_record_heap h x y) = smpre_record_heap (overlay T h) x y.
Proof.
rewrite /smpre_record_heap.
case: (C x.1.2) => //.
by rewrite !overlay_get // !overlay_put.
Qed.

Lemma smpre_overlay_cache h j t y :
  overlay T (smpre_cache_heap h j t y) = smpre_cache_heap (overlay T h) j t y.
Proof.
by rewrite /smpre_cache_heap !overlay_get // !overlay_put.
Qed.

Lemma smpre_inv_record h x y : smpre_inv h -> smpre_inv (smpre_record_heap h x y).
Proof.
move=> hi; rewrite /smpre_record_heap.
case: (C x.1.2) => //.
apply: smpre_inv_put => //.
exact: smpre_inv_put hi.
Qed.

Lemma smpre_inv_cache h j t y : smpre_inv h -> C t -> smpre_inv (smpre_cache_heap h j t y).
Proof.
move=> hi hc.
apply: smpre_inv_put => //.
exact: smpre_inv_target.
Qed.

Lemma smpre_bad_record h x y : bad T h -> bad T (smpre_record_heap h x y).
Proof.
move=> hb; rewrite /smpre_record_heap.
case: (C x.1.2) => //.
rewrite /bad bad_put // bad_put // get_set_heap_eq.
by move: hb; rewrite /bad; case: (smud_shadow.bad T h); case: (get_heap h image_loc).
Qed.

Lemma smpre_bad_cache h j t y : bad T h -> bad T (smpre_cache_heap h j t y).
Proof.
move=> hb.
rewrite /smpre_cache_heap /bad bad_put // bad_put // get_set_heap_eq.
by move: hb; rewrite /bad; case: (smud_shadow.bad T h); case: (get_heap h image_loc).
Qed.

Lemma smpre_record_hit h pp t m y j : C t ->
  getm (get_heap h (targets_loc T)) j = Some (t, y) ->
  bad T (smpre_record_heap h ((pp, t), m) y).
Proof.
move=> hc hj.
rewrite /smpre_record_heap /= hc /bad get_set_heap_eq.
by rewrite (smpre_image_hit _ j t y hj) !orbT.
Qed.

End State.

Lemma smpre_preserves_frame (L : Locations) (P : heap -> Prop)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) :
  (forall (l : Location) (v : l), fhas L l ->
    forall h, P h -> P (set_heap h l v)) -> completed_preserves P c.
Proof.
move=> hw.
have he := code_link_scheme L A c emptym vc.
rewrite -he.
apply: completed_preserves_link vc hw _.
move=> o ho x.
exfalso; exact: fhas_empty ho.
Qed.

Lemma smpre_ndist_or {A : choiceType} (B D : heap -> bool)
    (mu : {distr (A * heap) / Axioms.R}) :
  ndist (bad_pair (fun h => (B h || D h)%B)) mu =
  ndist (bad_pair D) (ndist (bad_pair B) mu).
Proof.
rewrite /ndist dlet_dlet_ext.
apply: eq_dlet => -[a h].
rewrite /bad_pair /=.
case hb: (B h); case hd: (D h) => /=.
- by rewrite dlet_null_ext.
- by rewrite dlet_null_ext.
- by rewrite dlet_unit_ext /bad_pair /= hd.
- by rewrite dlet_unit_ext /bad_pair /= hd.
Qed.
