(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.completed_kernel

    Moving an independent state randomization across adaptive code.
    Oracle commutation lifts to the entire execution, including aborts. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.rom Require Import completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Definition heap_kernel := heap -> {distr heap / Axioms.R}.

Definition lift_heap {A : choiceType} (K : heap_kernel)
    (mu : {distr (A * heap) / Axioms.R}) : {distr (A * heap) / Axioms.R} :=
  \dlet_(out <- mu) dmargin (fun h => (out.1, h)) (K out.2).

Lemma lift_heap_bind {A B : choiceType} (K : heap_kernel)
    (mu : {distr (A * heap) / Axioms.R})
    (F : A * heap -> {distr (B * heap) / Axioms.R}) :
  lift_heap K (\dlet_(out <- mu) F out) =
  \dlet_(out <- mu) lift_heap K (F out).
Proof. by rewrite /lift_heap dlet_dlet_ext. Qed.

Section Kernel.
Context (G0 G1 : raw_package) (I : Interface) (L : Locations).
Context (K : heap_kernel) (Inv : heap -> Prop).
Context (hget : forall h l, fhas L l -> forall s,
  s \in dinsupp (K h) -> get_heap s l = get_heap h l).
Context (hset : forall h l v, fhas L l ->
  K (set_heap h l v) = dmargin (fun s => set_heap s l v) (K h)).
Context (hinv : forall h l v, fhas L l -> Inv h -> Inv (set_heap h l v)).
Context (horacle : forall (o : opsig) (x : src o), fhas I o ->
  forall h, Inv h ->
  (\dlet_(s <- K h) completed_run (resolve G0 o x) s) =
  lift_heap K (completed_run (resolve G1 o x) h)).
Context (hpres : forall (o : opsig) (x : src o), fhas I o ->
  completed_preserves Inv (resolve G1 o x)).

Lemma completed_kernel_link {A : choiceType} (c : raw_code A)
    (vc : ValidCode L I c) : forall h, Inv h ->
  (\dlet_(s <- K h) completed_run (code_link c G0) s) =
  lift_heap K (completed_run (code_link c G1) h).
Proof.
induction vc as [a | o x k ho hk ih | l k hl hk ih |
  l v k hl hk ih | op k hk ih]; move=> h hi.
- cbn [code_link completed_run].
  by rewrite /lift_heap dlet_unit_ext dmarginE.
- cbn [code_link].
  rewrite !completed_run_bind.
  under eq_dlet do rewrite completed_run_bind.
  rewrite -dlet_dlet_ext (horacle o x ho h hi).
  rewrite /lift_heap.
  do 2 rewrite dlet_dlet_ext.
  apply: distr_ext => z.
  apply: eq_in_dlet => // -[[a|] s] hs z'.
  + rewrite dlet_dmargin_ext /=.
    rewrite (ih a s (hpres o x ho h hi (Some a, s) hs)).
    by [].
  + by rewrite dlet_dmargin_ext /= dlet_unit_ext dmarginE.
- cbn [code_link completed_run].
  transitivity (\dlet_(s <- K h)
    completed_run (code_link (k (get_heap h l)) G0) s).
  + apply: distr_ext => z.
    apply: eq_in_dlet => // s hs z'.
    by rewrite (hget h l hl s hs).
  + exact: ih.
- cbn [code_link completed_run].
  rewrite -(dlet_dmargin_ext (fun s => set_heap s l v)) -(hset h l v hl).
  apply: ih.
  exact: hinv.
- cbn [code_link completed_run].
  rewrite dlet_commut /lift_heap dlet_dlet_ext.
  apply: eq_dlet => -[a|] /=.
  + exact: ih.
  + by rewrite dlet_unit_ext dmarginE.
Qed.

End Kernel.

Lemma completed_kernel_frame (K : heap_kernel) (L : Locations)
    (hget : forall h l, fhas L l -> forall s,
      s \in dinsupp (K h) -> get_heap s l = get_heap h l)
    (hset : forall h l v, fhas L l ->
      K (set_heap h l v) = dmargin (fun s => set_heap s l v) (K h))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  (\dlet_(s <- K h) completed_run c s) = lift_heap K (completed_run c h).
Proof.
have he : code_link c emptym = c := code_link_scheme L A c emptym vc.
rewrite -he.
eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
  (I := [interface]).
- exact: hget.
- exact: hset.
- by [].
- move=> o x ho.
  exfalso; exact: fhas_empty ho.
- move=> o x ho.
  exfalso; exact: fhas_empty ho.
- exact: vc.
- by [].
Qed.

Lemma completed_kernel_bind (K : heap_kernel) {A B : choiceType}
    (c0 c1 : raw_code A) (k0 k1 : A -> raw_code B) h :
  (\dlet_(s <- K h) completed_run c0 s) = lift_heap K (completed_run c1 h) ->
  (forall x s, (\dlet_(s' <- K s) completed_run (k0 x) s') =
    lift_heap K (completed_run (k1 x) s)) ->
  (\dlet_(s <- K h) completed_run (bind c0 k0) s) =
    lift_heap K (completed_run (bind c1 k1) h).
Proof.
move=> hc hk.
rewrite completed_run_bind.
under eq_dlet do rewrite completed_run_bind.
rewrite -dlet_dlet_ext hc /lift_heap.
do 2 rewrite dlet_dlet_ext.
apply: eq_dlet => -[[x|] s].
- rewrite dlet_dmargin_ext /=.
  exact: hk.
- by rewrite dlet_dmargin_ext /= dlet_unit_ext dmarginE.
Qed.

Lemma completed_kernel_assert (K : heap_kernel) (A : choice_type)
    b (c : raw_code A) h :
  (\dlet_(s <- K h) completed_run c s) = lift_heap K (completed_run c h) ->
  (\dlet_(s <- K h) completed_run (#assert b ;; c) s) =
    lift_heap K (completed_run (#assert b ;; c) h).
Proof.
move=> hc.
under eq_dlet do rewrite completed_assert.
rewrite completed_assert.
case: b; first exact: hc.
by rewrite /lift_heap dlet_unit_ext dmarginE.
Qed.

Lemma completed_kernel_get (K : heap_kernel) (l : Location)
    {A : choiceType} (k : l -> raw_code A) h :
  (forall s, s \in dinsupp (K h) -> get_heap s l = get_heap h l) ->
  (forall x s, (\dlet_(s' <- K s) completed_run (k x) s') =
    lift_heap K (completed_run (k x) s)) ->
  (\dlet_(s <- K h) completed_run (x ← get l ;; k x) s) =
    lift_heap K (completed_run (x ← get l ;; k x) h).
Proof.
move=> hg hk.
cbn [completed_run].
transitivity (\dlet_(s <- K h) completed_run (k (get_heap h l)) s).
- apply: distr_ext => z.
  apply: eq_in_dlet => // s hs z'.
  by rewrite (hg s hs).
- exact: hk.
Qed.

Lemma completed_kernel_put (K : heap_kernel) (l : Location) (v : l)
    {A : choiceType} (c : raw_code A) h :
  K (set_heap h l v) = dmargin (fun s => set_heap s l v) (K h) ->
  (\dlet_(s <- K (set_heap h l v)) completed_run c s) =
    lift_heap K (completed_run c (set_heap h l v)) ->
  (\dlet_(s <- K h) completed_run (#put l := v ;; c) s) =
    lift_heap K (completed_run (#put l := v ;; c) h).
Proof.
move=> hw hc.
cbn [completed_run].
by rewrite -(dlet_dmargin_ext (fun s => set_heap s l v)) -hw.
Qed.
