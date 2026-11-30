(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_coupling

    Until HASH names the hidden key, fresh FQUERY inputs can be planted
    in the hidden row without changing any adversary-visible answer. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_state prf_invariant smud_shadow completion
  completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow GRing.Theory.
#[local] Open Scope package_scope.

Section Coupling.
Context (F : khf) (key : kh_K F).

Lemma prf_point {A : choiceType} (a : A) h :
  ndist (bad_pair (prf_bad F key)) (dunit (a, prf_overlay F key h)) =
  dmargin (tw_pair (prf_overlay F key))
    (ndist (bad_pair (prf_bad F key)) (dunit (a, h))).
Proof.
rewrite /ndist !dlet_unit_ext /bad_pair /= prf_overlay_bad.
case: (prf_bad F key h).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma prf_ndist {A : choiceType} (mu : {distr (A * heap) / Axioms.R}) :
  ndist (bad_pair (prf_bad F key)) (dmargin (tw_pair (prf_overlay F key)) mu) =
  dmargin (tw_pair (prf_overlay F key)) (ndist (bad_pair (prf_bad F key)) mu).
Proof.
rewrite /ndist dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[a h].
rewrite /bad_pair /tw_pair /= prf_overlay_bad.
case: (prf_bad F key h).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Context (hN : LosslessCode (kh_dN F)).

Lemma prf_read_couple h x :
  x \notin [seq pl.1 | pl <- prf_plants F key h] ->
  completed_run (read_hash F x) (prf_overlay F key h) =
  dmargin (tw_pair (prf_overlay F key)) (completed_run (read_hash F x) h).
Proof.
move=> hx.
rewrite /read_hash /rom_read /= prf_overlay_map (plant_table_get _ _ _ _ _ hx).
case: (getm (get_heap h (map_loc F)) x) => [y|].
- by rewrite dmarginE dlet_unit_ext.
- rewrite !completed_dist_bind // dmargin_dlet_ext.
  apply: eq_dlet => y /=.
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  rewrite -prf_overlay_map.
  by rewrite prf_overlay_insert_map.
Qed.

Lemma prf_read_good h x :
  x.1 != key \/ prf_bad F key h ->
  ndist (bad_pair (prf_bad F key)) (completed_run (read_hash F x) (prf_overlay F key h)) =
  dmargin (tw_pair (prf_overlay F key))
    (ndist (bad_pair (prf_bad F key)) (completed_run (read_hash F x) h)).
Proof.
case=> [hx|hb].
- rewrite prf_read_couple; first exact: prf_other_key.
  exact: prf_ndist.
- have h0 : ndist (bad_pair (prf_bad F key))
      (completed_run (read_hash F x) (prf_overlay F key h)) = dnull.
  { apply: ndist_all_bad => out ho.
    apply: prf_read_bad ho.
    by rewrite prf_overlay_bad. }
  have h1 : ndist (bad_pair (prf_bad F key))
      (completed_run (read_hash F x) h) = dnull.
  { apply: ndist_all_bad => out ho.
    exact: (prf_read_bad F key x h hb out ho). }
  by rewrite h0 h1 dmarginE dlet_null_ext.
Qed.

Lemma prf_hash_couple q h x :
  ndist (bad_pair (prf_bad F key))
    (completed_run (hash_body F q x) (prf_overlay F key h)) =
  dmargin (tw_pair (prf_overlay F key))
    (ndist (bad_pair (prf_bad F key)) (completed_run (hash_body F q x) h)).
Proof.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
rewrite prf_overlay_get //.
case: (_ < q)%nat; last first.
{ rewrite assertD_false !completed_bind_fail.
  exact: prf_point. }
rewrite assertD_true.
cbn [bind completed_run].
rewrite !(get_set_heap_neq _ (rom_count_loc 4101)) // prf_overlay_get //.
rewrite -(prf_overlay_put F key h (rom_count_loc 4101) _) //.
rewrite -prf_overlay_put //.
apply: prf_read_good.
case hx: (x.1 == key).
- right. by rewrite /prf_bad get_set_heap_eq in_cons eq_sym hx.
- by left.
Qed.

Lemma prf_query_tail h m :
  prf_inv F key h -> ~~ prf_bad F key h ->
  (key, m) \notin [seq pl.1 | pl <- prf_plants F key h] ->
  ndist (bad_pair (prf_bad F key))
    (completed_run
      (y ← read_hash F (key, m) ;;
       ps ← get (plants_loc F) ;;
       #put (plants_loc F) := (m, y) :: ps ;; ret y) (prf_overlay F key h)) =
  dmargin (tw_pair (prf_overlay F key))
    (ndist (bad_pair (prf_bad F key))
      (completed_run
        (y ← kh_dN F ;;
         ps ← get (plants_loc F) ;;
         #put (plants_loc F) := (m, y) :: ps ;; ret y) h)).
Proof.
move=> hi hb hm.
rewrite /read_hash /rom_read.
cbn [bind completed_run].
rewrite prf_overlay_map (plant_table_get _ _ _ _ _ hm).
rewrite (prf_unqueried F key h m hi hb).
rewrite bind_assoc !completed_dist_bind // !ndist_dlet dmargin_dlet_ext.
apply: eq_dlet => y.
cbn [bind completed_run].
rewrite get_set_heap_neq // prf_overlay_get //.
rewrite -prf_overlay_map -(prf_overlay_insert_plant F key h (m, y)).
exact: prf_point.
Qed.

Lemma prf_query_couple p h m :
  prf_inv F key h ->
  ndist (bad_pair (prf_bad F key))
    (completed_run (query_body F p true m) (prf_overlay F key h)) =
  dmargin (tw_pair (prf_overlay F key))
    (ndist (bad_pair (prf_bad F key)) (completed_run (query_body F p false m) h)).
Proof.
move=> hi.
case hb: (prf_bad F key h).
- have h0 : ndist (bad_pair (prf_bad F key))
      (completed_run (query_body F p true m) (prf_overlay F key h)) = dnull.
  { apply: ndist_all_bad => out ho.
    apply: prf_query_bad ho. by rewrite prf_overlay_bad hb. }
  have h1 : ndist (bad_pair (prf_bad F key))
      (completed_run (query_body F p false m) h) = dnull.
  { apply: ndist_all_bad => out ho.
    exact: (prf_query_bad F key p false m h hb out ho). }
  by rewrite h0 h1 dmarginE dlet_null_ext.
- rewrite /query_body /get_key.
  cbn [bind completed_run].
  rewrite prf_overlay_get // !completed_assert.
  case: (_ < p)%nat; last exact: prf_point.
  case hm: (m \notin _); last exact: prf_point.
  cbn [bind completed_run].
  rewrite !get_set_heap_neq // (proj1 hi).
  cbn [bind completed_run].
  rewrite -prf_overlay_put //.
  apply: prf_query_tail.
  + exact: prf_inv_reserve.
  + by rewrite prf_bad_put // hb.
  + rewrite /prf_plants get_set_heap_neq //.
    exact: prf_fresh_message hi hm.
Qed.

Lemma prf_oracle_couple p q (o : opsig) (x : src o) :
  fhas (I_PRF_rom F) o -> forall h, prf_inv F key h ->
  ndist (bad_pair (prf_bad F key))
    (completed_run (resolve (prf_shadow_game F p q true) o x) (prf_overlay F key h)) =
  dmargin (tw_pair (prf_overlay F key))
    (ndist (bad_pair (prf_bad F key))
      (completed_run (resolve (prf_shadow_game F p q false) o x) h)).
Proof.
move=> ho h hi; fmap_invert ho.
- rewrite !shadow_query_resolve. exact: prf_query_couple.
- rewrite !shadow_hash_resolve. exact: prf_hash_couple.
Qed.

End Coupling.
