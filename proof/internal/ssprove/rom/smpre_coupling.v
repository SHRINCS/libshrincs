(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_coupling

    Extend the SM-UD hidden-input coupling by the image-hit event and
    compose it with target caching, output logging and CHECK replies. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_coupling
  smud_shadow_invariant smpre smpre_cached smpre_shadow smpre_state smpre_invariant
  completion completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smud_shadow smpre_rom smpre_cached smpre_shadow.
#[local] Open Scope package_scope.

Section Coupling.
Context (T : thf) (C : th_T T -> bool).

Lemma smpre_point {A : choiceType} (a : A) h :
  ndist (bad_pair (bad T)) (dunit (a, overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) (dunit (a, h))).
Proof.
rewrite /ndist !dlet_unit_ext /bad_pair /= smpre_overlay_bad.
case: (bad T h).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma smpre_strengthen {A : choiceType} (mu0 mu1 : {distr (A * heap) / Axioms.R}) :
  ndist (bad_pair (smud_shadow.bad T)) mu0 =
    dmargin (tw_pair (overlay T)) (ndist (bad_pair (smud_shadow.bad T)) mu1) ->
  ndist (bad_pair (bad T)) mu0 =
    dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) mu1).
Proof.
move=> he.
rewrite /bad !smpre_ndist_or he.
rewrite /ndist dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[a h].
rewrite /bad_pair /tw_pair /= overlay_get //.
case: (get_heap h image_loc).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma smpre_bind_couple {A B : choiceType}
    (c0 c1 : raw_code A) (k0 k1 : A -> raw_code B) h :
  ndist (bad_pair (bad T)) (completed_run c0 (overlay T h)) =
    dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) (completed_run c1 h)) ->
  (forall x, completed_preserves (fun s => is_true (bad T s)) (k0 x)) ->
  (forall x, completed_preserves (fun s => is_true (bad T s)) (k1 x)) ->
  (forall x s, (Some x, s) \in dinsupp (completed_run c1 h) ->
    ndist (bad_pair (bad T)) (completed_run (k0 x) (overlay T s)) =
      dmargin (tw_pair (overlay T))
        (ndist (bad_pair (bad T)) (completed_run (k1 x) s))) ->
  ndist (bad_pair (bad T)) (completed_run (bind c0 k0) (overlay T h)) =
    dmargin (tw_pair (overlay T))
      (ndist (bad_pair (bad T)) (completed_run (bind c1 k1) h)).
Proof.
move=> hc hb0 hb1 hk.
rewrite !completed_run_bind.
apply: ndist_bind_transform.
- exact: hc.
- move=> [[x|] s] hb /=; rewrite /bad_pair /= in hb.
  + apply: ndist_all_bad => out ho. exact: (hb0 x s hb out ho).
  + by rewrite /ndist dlet_unit_ext /bad_pair /= hb.
- move=> [[x|] s] hb /=; rewrite /bad_pair /= in hb.
  + apply: ndist_all_bad => out ho. exact: (hb1 x s hb out ho).
  + by rewrite /ndist dlet_unit_ext /bad_pair /= hb.
- move=> [[x|] s] hout /=.
  + have [hs _] := dinsupp_ndist _ _ _ hout.
    exact: hk hs.
  + exact: smpre_point.
Qed.

Lemma smpre_record_couple h x y :
  ndist (bad_pair (bad T)) (completed_run (record T C x y) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (record T C x y) h)).
Proof.
rewrite !smpre_record_run -smpre_overlay_record.
exact: smpre_point.
Qed.

Lemma smpre_cache_couple h j t y :
  ndist (bad_pair (bad T)) (completed_run (smpre_cache T j t y) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (smpre_cache T j t y) h)).
Proof.
rewrite !smpre_cache_run -smpre_overlay_cache.
exact: smpre_point.
Qed.

Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T))
  (hPP : LosslessCode (th_dPP T)).

Lemma smpre_query_couple p h t : smpre_inv T C h ->
  ndist (bad_pair (bad T)) (completed_run (query_body T C p true t) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (query_body T C p false t) h)).
Proof.
move=> hi.
rewrite /query_body.
cbn [bind completed_run].
rewrite overlay_get //.
apply: smpre_bind_couple.
- apply: smpre_strengthen.
  exact: (shadow_query_couple T hN hM hPP C p h t (proj1 hi)).
- move=> y; exact: smpre_cache_bad.
- move=> y; exact: smpre_cache_bad.
- move=> y s hs; exact: smpre_cache_couple.
Qed.

Lemma smpre_hash_couple q h x : smpre_inv T C h ->
  ndist (bad_pair (bad T)) (completed_run (hash_body T C q x) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (hash_body T C q x) h)).
Proof.
move=> hi; rewrite /hash_body.
apply: smpre_bind_couple.
- apply: smpre_strengthen.
  exact: (shadow_hash_couple T hN C q h x (proj1 hi)).
- move=> y; exact: smpre_record_bad.
- move=> y; exact: smpre_record_bad.
- move=> y s hs; exact: smpre_record_couple.
Qed.

Lemma smpre_seed_couple h :
  ndist (bad_pair (bad T)) (completed_run (get_pp T) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (get_pp T) h)).
Proof.
rewrite /get_pp.
cbn [bind completed_run].
rewrite overlay_get //.
case: (get_heap h (ud_pp_loc T)) => [pp|].
- exact: smpre_point.
- rewrite !completed_dist_bind // !ndist_dlet dmargin_dlet_ext.
  apply: eq_dlet => pp.
  cbn [bind completed_run].
  rewrite -overlay_put //.
  exact: smpre_point.
Qed.

Lemma smpre_check_hash_couple q b h pp t m y0 j :
  smpre_inv T C h -> getm (get_heap h (targets_loc T)) j = Some (t, y0) ->
  ndist (bad_pair (bad T))
    (completed_run (y ← hash_body T C q ((pp, t), m) ;;
      ret (if b then y == y0 else false)) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run (hash_body T C q ((pp, t), m) ;; ret false) h)).
Proof.
move=> hi hj.
have hc : C t := (proj2 hi) j t y0 hj.
rewrite /hash_body [in LHS]bind_assoc [in RHS]bind_assoc.
apply: smpre_bind_couple.
- apply: smpre_strengthen.
  exact: (shadow_hash_couple T hN C q h ((pp, t), m) (proj1 hi)).
- move=> y.
  apply: completed_preserves_bind (smpre_record_bad T C _ y) _.
  by move=> z s hs out /= /in_dunit ->.
- move=> y.
  apply: completed_preserves_bind (smpre_record_bad T C _ y) _.
  by move=> z s hs out /= /in_dunit ->.
- move=> y s hs.
  have he := smpre_base_target_map T (smud_shadow.hash_body T C q ((pp, t), m))
    (smud_shadow.hash_body_valid T C q _ _) h (Some y, s) hs.
  have hj' : getm (get_heap s (targets_loc T)) j = Some (t, y0) by rewrite he.
  rewrite !completed_run_bind !smpre_record_run !dlet_unit_ext /=.
  rewrite -smpre_overlay_record.
  case hy: (y == y0).
  + move/eqP: hy => ->.
    have hb := smpre_record_hit T C s pp t m y0 j hc hj'.
    rewrite /ndist !dlet_unit_ext /bad_pair /= smpre_overlay_bad hb.
    by rewrite dmarginE dlet_null_ext.
  + case: b => /=; exact: smpre_point.
Qed.

Lemma smpre_check_couple q b h j m : smpre_inv T C h ->
  ndist (bad_pair (bad T)) (completed_run (check_body T C q b j m) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (check_body T C q false j m) h)).
Proof.
move=> hi; rewrite /check_body.
cbn [bind completed_run].
rewrite overlay_get // !completed_assert.
case: (get_heap h ud_rev_loc); last exact: smpre_point.
cbn [bind completed_run].
rewrite overlay_get //.
case hj: (getm _ j) => [[t y]|]; last exact: smpre_point.
apply: smpre_bind_couple.
- exact: smpre_seed_couple.
- move=> pp.
  apply: completed_preserves_bind (smpre_hash_bad T C q _) _.
  by move=> z s hs out /= /in_dunit ->.
- move=> pp.
  apply: completed_preserves_bind (smpre_hash_bad T C q _) _.
  by move=> z s hs out /= /in_dunit ->.
- move=> pp s hs.
  have hi' := smpre_seed_inv T C h hi (Some pp, s) hs.
  have he := smpre_base_target_map T (get_pp T)
    (smpre_base_seed_valid T _) h (Some pp, s) hs.
  apply: (smpre_check_hash_couple q b s pp t m y j hi').
  by rewrite he.
Qed.

Lemma smpre_oracle_couple p q b (o : opsig) (x : src o) :
  fhas (I_SMPRE_rom T) o -> forall h, smpre_inv T C h ->
  ndist (bad_pair (bad T))
    (completed_run (resolve (smpre_shadow_game T C p q true b) o x) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run (resolve (smpre_shadow_game T C p q false false) o x) h)).
Proof.
move=> ho h hi; fmap_invert ho.
- rewrite !query_resolve. exact: smpre_query_couple.
- case: x.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  apply: smpre_strengthen. exact: shadow_reveal_couple.
- case: x => j m.
  rewrite !check_resolve. exact: smpre_check_couple.
- case: x => t m.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  apply: smpre_strengthen.
  exact: (shadow_eval_couple T hN hPP C h t m (proj1 hi)).
- rewrite !hash_resolve. exact: smpre_hash_couple.
Qed.

End Coupling.
