(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.completed_coupling

    Lift a good-event oracle coupling through arbitrary adaptive code,
    retaining aborted runs. The heap transformation may insert hidden
    random-function entries that are invisible until the bad event. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.rom Require Import completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Lemma ndist_bind_transform {A B : choiceType} (Bad : heap -> bool)
    (Th : heap -> heap) (mu0 mu1 : {distr (A * heap) / Axioms.R})
    (F0 F1 : A * heap -> {distr (B * heap) / Axioms.R}) :
  ndist (bad_pair Bad) mu0 = dmargin (tw_pair Th) (ndist (bad_pair Bad) mu1) ->
  (forall q, bad_pair Bad q -> ndist (bad_pair Bad) (F0 q) = dnull) ->
  (forall q, bad_pair Bad q -> ndist (bad_pair Bad) (F1 q) = dnull) ->
  (forall q, q \in dinsupp (ndist (bad_pair Bad) mu1) ->
    ndist (bad_pair Bad) (F0 (tw_pair Th q)) =
      dmargin (tw_pair Th) (ndist (bad_pair Bad) (F1 q))) ->
  ndist (bad_pair Bad) (\dlet_(q <- mu0) F0 q) =
    dmargin (tw_pair Th) (ndist (bad_pair Bad) (\dlet_(q <- mu1) F1 q)).
Proof.
move=> hmu hb0 hb1 hf.
rewrite !ndist_dlet.
have he0 : \dlet_(q <- mu0) ndist (bad_pair Bad) (F0 q) =
    \dlet_(q <- ndist (bad_pair Bad) mu0) ndist (bad_pair Bad) (F0 q).
{ apply: dlet_ndist => q _ hq.
  exact: hb0. }
have he1 : \dlet_(q <- mu1) ndist (bad_pair Bad) (F1 q) =
    \dlet_(q <- ndist (bad_pair Bad) mu1) ndist (bad_pair Bad) (F1 q).
{ apply: dlet_ndist => q _ hq.
  exact: hb1. }
rewrite he0 he1 hmu dlet_dmargin_ext dmargin_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // q hq z'.
by rewrite (hf q hq).
Qed.

Section Coupling.
Context (G0 G1 : raw_package) (I : Interface) (L : Locations).
Context (Th : heap -> heap) (Bad : heap -> bool) (Inv : heap -> Prop).
Context (hTh_bad : forall h, Bad (Th h) = Bad h).
Context (hTh_get : forall h l, fhas L l -> get_heap (Th h) l = get_heap h l).
Context (hTh_set : forall h l v, fhas L l ->
  Th (set_heap h l v) = set_heap (Th h) l v).
Context (hBad_set : forall h l v, fhas L l -> Bad (set_heap h l v) = Bad h).
Context (hInv_set : forall h l v, fhas L l -> Inv h -> Inv (set_heap h l v)).
Context (hOracle : forall (o : opsig) (x : src o), fhas I o ->
  forall h, Inv h ->
  ndist (bad_pair Bad) (completed_run (resolve G0 o x) (Th h)) =
    dmargin (tw_pair Th) (ndist (bad_pair Bad) (completed_run (resolve G1 o x) h))).
Context (hPres : forall (o : opsig) (x : src o), fhas I o ->
  completed_preserves Inv (resolve G1 o x)).
Context (hMono0 : forall (o : opsig) (x : src o), fhas I o ->
  completed_preserves (fun h => is_true (Bad h)) (resolve G0 o x)).
Context (hMono1 : forall (o : opsig) (x : src o), fhas I o ->
  completed_preserves (fun h => is_true (Bad h)) (resolve G1 o x)).

Lemma completed_bad_mono G
    (hMono : forall (o : opsig) (x : src o), fhas I o ->
      completed_preserves (fun h => is_true (Bad h)) (resolve G o x))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L I c) :
  completed_preserves (fun h => is_true (Bad h)) (code_link c G).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h hh.
  by rewrite hBad_set.
- move=> o ho x.
  exact: hMono.
Qed.

Lemma completed_couple {A : choiceType} (c : raw_code A)
    (vc : ValidCode L I c) : forall h, Inv h ->
  ndist (bad_pair Bad) (completed_run (code_link c G0) (Th h)) =
    dmargin (tw_pair Th) (ndist (bad_pair Bad)
      (completed_run (code_link c G1) h)).
Proof.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH
                | l v k Hl Hk IH | op k Hk IH]; move=> h hi.
- cbn [code_link completed_run].
  rewrite /ndist !dlet_unit_ext /bad_pair /= hTh_bad.
  case: (Bad h).
  + by rewrite dmarginE dlet_null_ext.
  + by rewrite dmarginE dlet_unit_ext.
- cbn [code_link].
  rewrite !completed_run_bind.
  apply: ndist_bind_transform.
  + exact: hOracle.
  + move=> [[a|] s] hb /=; rewrite /bad_pair /= in hb.
    * apply: ndist_all_bad => out ho.
      exact: (completed_bad_mono G0 hMono0 _ (Hk a) s hb out ho).
    * by rewrite /ndist dlet_unit_ext /bad_pair /= hb.
  + move=> [[a|] s] hb /=; rewrite /bad_pair /= in hb.
    * apply: ndist_all_bad => out ho.
      exact: (completed_bad_mono G1 hMono1 _ (Hk a) s hb out ho).
    * by rewrite /ndist dlet_unit_ext /bad_pair /= hb.
  + move=> [[a|] s] hout /=.
    * have [hs _] := dinsupp_ndist _ _ _ hout.
      apply: IH.
      exact: (hPres o x Ho h hi (Some a, s) hs).
    * rewrite /ndist !dlet_unit_ext /bad_pair /= hTh_bad.
      case: (Bad s).
      -- by rewrite dmarginE dlet_null_ext.
      -- by rewrite dmarginE dlet_unit_ext.
- cbn [code_link completed_run].
  rewrite (hTh_get h l Hl).
  exact: IH.
- cbn [code_link completed_run].
  rewrite -(hTh_set h l v Hl).
  apply: IH.
  exact: hInv_set.
- cbn [code_link completed_run].
  rewrite !ndist_dlet dmargin_dlet_ext.
  apply: eq_dlet => -[a|] /=.
  + exact: IH.
  + rewrite /ndist !dlet_unit_ext /bad_pair /= hTh_bad.
    case: (Bad h).
    * by rewrite dmarginE dlet_null_ext.
    * by rewrite dmarginE dlet_unit_ext.
Qed.

End Coupling.

