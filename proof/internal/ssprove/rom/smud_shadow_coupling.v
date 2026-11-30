(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_shadow_coupling

    The challenge sampler and lazy random function agree outside the
    event that a charged HASH input hits a hidden challenge input. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state completion completed_invariant
  completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow GRing.Theory.
#[local] Open Scope package_scope.

Section Coupling.
Context (T : thf).

Lemma shadow_point {A : choiceType} (a : A) h :
  ndist (bad_pair (bad T)) (dunit (a, overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) (dunit (a, h))).
Proof.
rewrite /ndist !dlet_unit_ext /bad_pair /= overlay_bad.
case: (bad T h).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Context (hN : LosslessCode (th_dN T)).

Lemma shadow_read_hash h x :
  x \notin [seq pl.1 | pl <- get_heap h (plants_loc T)] ->
  completed_run (read_hash T x) (overlay T h) =
  dmargin (tw_pair (overlay T)) (completed_run (read_hash T x) h).
Proof.
move=> hx.
rewrite /read_hash /rom_read /= overlay_get_map (plant_table_get _ _ _ _ _ hx).
case: (getm (get_heap h (map_loc T)) x) => [y|].
- by rewrite dmarginE dlet_unit_ext.
- rewrite !completed_dist_bind // dmargin_dlet_ext.
  apply: eq_dlet => y /=.
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  rewrite -overlay_get_map.
  by rewrite overlay_insert_map.
Qed.

Lemma shadow_challenge_tail C h x :
  shadow_inv T C h -> C x.1.2 ->
  x \notin [seq pl.1 | pl <- get_heap h (plants_loc T)] ->
  ndist (bad_pair (bad T))
    (completed_run
      (y ← read_hash T x ;;
       ps ← get (plants_loc T) ;;
       #put (plants_loc T) := (x, y) :: ps ;;
       ret y) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run
        (y ← th_dN T ;;
         ps ← get (plants_loc T) ;;
         #put (plants_loc T) := (x, y) :: ps ;;
         ret y) h)).
Proof.
move=> hi hc hx.
rewrite /read_hash /rom_read.
cbn [bind completed_run].
rewrite overlay_get_map (plant_table_get _ _ _ _ _ hx).
rewrite completed_dist_bind // ndist_dlet dmargin_dlet_ext.
case hq: (project_input T x \in get_heap h (queries_loc T)).
- case: (getm (get_heap h (map_loc T)) x) => [y|].
  + cbn [bind completed_run].
    rewrite /ndist dlet_unit_ext /bad_pair /= bad_insert_plant.
    rewrite /plant_input overlay_get // hq /=.
    symmetry.
    apply: distr_ext => z.
    rewrite dletE dnullE.
    apply: psum_eq0 => v.
    rewrite dlet_unit_ext /bad_pair /= bad_insert_plant.
    by rewrite /plant_input hq /= dmarginE dlet_null_ext dnullE mulr0.
  + rewrite bind_assoc completed_dist_bind // ndist_dlet.
    apply: eq_dlet => y.
    cbn [bind completed_run].
    rewrite /ndist !dlet_unit_ext /bad_pair /= !bad_insert_plant.
    rewrite /plant_input get_set_heap_neq // overlay_get // hq /=.
    by rewrite dmarginE dlet_null_ext.
- have hm : getm (get_heap h (map_loc T)) x = None.
  { apply: shadow_unqueried hi hc _.
    by rewrite hq. }
  rewrite hm bind_assoc completed_dist_bind // ndist_dlet.
  apply: eq_dlet => y.
  cbn [bind completed_run].
  rewrite get_set_heap_neq // overlay_get //.
  rewrite -overlay_get_map -(overlay_insert_plant T h (x, y)).
  exact: shadow_point.
Qed.

Lemma shadow_ndist {A : choiceType} (mu : {distr (A * heap) / Axioms.R}) :
  ndist (bad_pair (bad T)) (dmargin (tw_pair (overlay T)) mu) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) mu).
Proof.
rewrite /ndist dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[a h].
rewrite /bad_pair /tw_pair /= overlay_bad.
case: (bad T h).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma shadow_read_bad x :
  completed_preserves (fun h => is_true (bad T h)) (read_hash T x).
Proof.
move=> h hb out.
rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y hy]]; first exact: hb.
  move: hy => /in_dunit -> /=.
  by rewrite bad_put.
Qed.

Lemma shadow_read_good h x :
  x \notin [seq pl.1 | pl <- get_heap h (plants_loc T)] \/ bad T h ->
  ndist (bad_pair (bad T)) (completed_run (read_hash T x) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (read_hash T x) h)).
Proof.
case=> [hx|hb].
- by rewrite (shadow_read_hash h x hx) shadow_ndist.
- have h0 : ndist (bad_pair (bad T))
      (completed_run (read_hash T x) (overlay T h)) = dnull.
  { apply: ndist_all_bad => out ho.
    apply: shadow_read_bad ho.
    by rewrite overlay_bad. }
  have h1 : ndist (bad_pair (bad T)) (completed_run (read_hash T x) h) = dnull.
  { apply: ndist_all_bad => out ho.
    exact: (shadow_read_bad x h hb out ho). }
  by rewrite h0 h1 dmarginE dlet_null_ext.
Qed.

Lemma shadow_project_fresh h x :
  project_input T x \notin [seq plant_input T pl | pl <- get_heap h (plants_loc T)] ->
  x \notin [seq pl.1 | pl <- get_heap h (plants_loc T)].
Proof.
move=> hx.
apply/negP => /mapP [pl hpl he].
move/negP: hx; apply.
apply/mapP.
exists pl => //.
by rewrite /plant_input -he.
Qed.

Lemma shadow_hash_couple C q h x :
  shadow_inv T C h ->
  ndist (bad_pair (bad T)) (completed_run (hash_body T C q x) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (hash_body T C q x) h)).
Proof.
move=> hi.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
rewrite overlay_get //.
case: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false !completed_bind_fail.
  exact: shadow_point. }
rewrite assertD_true.
cbn [bind completed_run].
rewrite !(get_set_heap_neq _ count_loc) // overlay_get //.
rewrite -(overlay_put T h count_loc (get_heap h count_loc).+1) //.
set h' := set_heap h count_loc (get_heap h count_loc).+1.
have hp : get_heap h' (plants_loc T) = get_heap h (plants_loc T).
{ by rewrite /h' get_set_heap_neq. }
case hc: (C x.1.2).
- rewrite -(overlay_put T h' (queries_loc T) _) //.
  apply: shadow_read_good.
  case hx: (project_input T x \in
      [seq plant_input T pl | pl <- get_heap h (plants_loc T)]).
  + right.
    rewrite -{1}(get_set_heap_neq h count_loc (get_heap h count_loc).+1
      (queries_loc T)) //.
    by rewrite bad_insert_query hp hx.
  + left.
    apply: shadow_project_fresh.
    by rewrite get_set_heap_neq // hp hx.
- rewrite -(overlay_put T h' (queries_loc T) _) //.
  apply: shadow_read_good.
  left.
  rewrite get_set_heap_neq // hp.
  apply: shadow_outside_class hi _.
  by rewrite hc.
Qed.

Context (hM : LosslessCode (th_dM T)) (hPP : LosslessCode (th_dPP T)).

Lemma shadow_query_sample C h pp t :
  shadow_inv T C h -> C t ->
  (forall x, ((pp, t), x) \notin [seq pl.1 | pl <- get_heap h (plants_loc T)]) ->
  ndist (bad_pair (bad T))
    (completed_run
      (x ← th_dM T ;;
       y ← read_hash T ((pp, t), x) ;;
       ps ← get (plants_loc T) ;;
       #put (plants_loc T) := (((pp, t), x), y) :: ps ;;
       ret y) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run
        (x ← th_dM T ;;
         y ← th_dN T ;;
         ps ← get (plants_loc T) ;;
         #put (plants_loc T) := (((pp, t), x), y) :: ps ;;
         ret y) h)).
Proof.
move=> hi hc hx.
rewrite !completed_dist_bind // !ndist_dlet dmargin_dlet_ext.
apply: eq_dlet => x.
exact: (shadow_challenge_tail C h ((pp, t), x) hi hc (hx x)).
Qed.

Lemma shadow_query_seed C h t :
  shadow_inv T C h -> C t ->
  (forall pp x, ((pp, t), x) \notin [seq pl.1 | pl <- get_heap h (plants_loc T)]) ->
  ndist (bad_pair (bad T))
    (completed_run
      (pp ← get_pp T ;;
       x ← th_dM T ;;
       y ← read_hash T ((pp, t), x) ;;
       ps ← get (plants_loc T) ;;
       #put (plants_loc T) := (((pp, t), x), y) :: ps ;;
       ret y) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run
        (pp ← get_pp T ;;
         x ← th_dM T ;;
         y ← th_dN T ;;
         ps ← get (plants_loc T) ;;
         #put (plants_loc T) := (((pp, t), x), y) :: ps ;;
         ret y) h)).
Proof.
move=> hi hc hx.
rewrite /get_pp.
cbn [bind completed_run].
rewrite overlay_get //.
case: (get_heap h (ud_pp_loc T)) => [pp|].
- cbn [bind completed_run].
  exact: shadow_query_sample hi hc (hx pp).
- rewrite !bind_assoc !completed_dist_bind // !ndist_dlet dmargin_dlet_ext.
  apply: eq_dlet => pp.
  cbn [bind completed_run].
  rewrite -(overlay_put T h (ud_pp_loc T) (Some pp)) //.
  apply: (shadow_query_sample C) => //.
  + apply: shadow_inv_put => //.
  + move=> x.
    by rewrite get_set_heap_neq //; exact: hx.
Qed.

Lemma shadow_query_couple C p h t :
  shadow_inv T C h ->
  ndist (bad_pair (bad T)) (completed_run (query_body T C p true t) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (query_body T C p false t) h)).
Proof.
move=> hi.
rewrite /query_body !completed_assert.
case hc: (C t); last exact: shadow_point.
cbn [completed_run].
rewrite overlay_get // !completed_assert.
case: (~~ get_heap h ud_rev_loc); last exact: shadow_point.
cbn [completed_run].
rewrite overlay_get // !completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat; last exact: shadow_point.
case ht: (t \notin get_heap h (ud_tws_loc T)); last exact: shadow_point.
cbn [completed_run].
rewrite -(overlay_put T h (ud_tws_loc T) (rcons (get_heap h (ud_tws_loc T)) t)) //.
apply: (shadow_query_seed C) => //.
- exact: shadow_inv_reserve.
- move=> pp x.
  rewrite get_set_heap_neq //.
  exact: shadow_fresh_target hi ht.
Qed.

Lemma shadow_eval_couple C h t m :
  shadow_inv T C h ->
  ndist (bad_pair (bad T))
    (completed_run
      (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m))
      (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run
        (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)) h)).
Proof.
move=> hi.
rewrite !completed_assert.
case hc: (C t) => /=; first exact: shadow_point.
rewrite /get_pp.
cbn [bind completed_run].
rewrite overlay_get //.
case: (get_heap h (ud_pp_loc T)) => [pp|].
- cbn [bind completed_run].
  apply: shadow_read_good.
  left.
  apply: shadow_outside_class hi _.
  by rewrite /= hc.
- rewrite !bind_assoc !completed_dist_bind // !ndist_dlet dmargin_dlet_ext.
  apply: eq_dlet => pp.
  cbn [bind completed_run].
  rewrite -(overlay_put T h (ud_pp_loc T) (Some pp)) //.
  apply: shadow_read_good.
  left.
  rewrite get_set_heap_neq //.
  apply: shadow_outside_class hi _.
  by rewrite /= hc.
Qed.

Lemma shadow_reveal_couple h :
  ndist (bad_pair (bad T))
    (completed_run (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp)
      (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp) h)).
Proof.
rewrite /get_pp.
cbn [bind completed_run].
rewrite overlay_get //.
case: (get_heap h (ud_pp_loc T)) => [pp|].
- cbn [bind completed_run].
  rewrite -(overlay_put T h ud_rev_loc true) //.
  exact: shadow_point.
- rewrite !bind_assoc !completed_dist_bind // !ndist_dlet dmargin_dlet_ext.
  apply: eq_dlet => pp.
  cbn [bind completed_run].
  rewrite -(overlay_put T h (ud_pp_loc T) (Some pp)) //.
  rewrite -overlay_put //.
  exact: shadow_point.
Qed.

Lemma shadow_oracle_couple C p q (o : opsig) (x : src o) :
  fhas (I_SMUD_rom T) o -> forall h, shadow_inv T C h ->
  ndist (bad_pair (bad T))
    (completed_run (resolve (shadow_game T C p q true) o x) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run (resolve (shadow_game T C p q false) o x) h)).
Proof.
move=> ho h hi.
fmap_invert ho.
- rewrite !shadow_query_resolve.
  exact: shadow_query_couple.
- case: x.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_reveal_couple.
- case: x => t m.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_eval_couple.
- rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_hash_couple.
Qed.

End Coupling.
