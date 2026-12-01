(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.heap_erasure

    Remove finitely many proof-only locations. Code that cannot access
    those locations commutes with erasure in completed semantics. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.rom Require Import completion completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Definition erase_heap (ids : seq nat) (h : heap) : heap :=
  foldr (fun id h => remm h id) h ids.

Lemma erase_heap_getm ids h k :
  getm (erase_heap ids h) k = if k \in ids then None else getm h k.
Proof.
elim: ids => [|id ids ih] //=.
rewrite remmE ih in_cons.
by case: (k == id); case: (k \in ids).
Qed.

Lemma erase_heap_empty ids : erase_heap ids empty_heap = empty_heap.
Proof.
apply/eq_fmap => k.
rewrite erase_heap_getm emptymE.
by case: (k \in ids).
Qed.

Lemma erase_heap_get ids h (l : Location) : l.1 \notin ids ->
  get_heap (erase_heap ids h) l = get_heap h l.
Proof. by move=> hn; rewrite /get_heap erase_heap_getm (negbTE hn). Qed.

Lemma erase_heap_put ids h (l : Location) (v : l) : l.1 \notin ids ->
  erase_heap ids (set_heap h l v) = set_heap (erase_heap ids h) l v.
Proof.
move=> hn.
apply/eq_fmap => k.
rewrite /set_heap erase_heap_getm !setmE erase_heap_getm.
case: (eqVneq k l.1) => [->|hk].
- by rewrite (negbTE hn).
- by case: (k \in ids).
Qed.

Lemma erase_heap_hidden ids h (l : Location) (v : l) : l.1 \in ids ->
  erase_heap ids (set_heap h l v) = erase_heap ids h.
Proof.
move=> hl.
apply/eq_fmap => k.
rewrite /set_heap !erase_heap_getm setmE.
case: (eqVneq k l.1) => [->|hk].
- by rewrite hl.
- by [].
Qed.

Lemma erase_heap_frame ids (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 \notin ids)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  completed_run c (erase_heap ids h) =
  dmargin (tw_pair (erase_heap ids)) (completed_run c h).
Proof.
have hk : (\dlet_(s <- dunit (erase_heap ids h)) completed_run c s) =
    lift_heap (fun s => dunit (erase_heap ids s)) (completed_run c h).
{ eapply completed_kernel_frame with (L := L)
    (K := fun s => dunit (erase_heap ids s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    exact: erase_heap_get (hloc l hl).
  - move=> s l v hl.
    by rewrite dmarginE dlet_unit_ext erase_heap_put //; exact: hloc.
  - exact: vc. }
rewrite dlet_unit_ext in hk.
rewrite hk /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma completed_transport_bind (F : heap -> heap) {A B : choiceType}
    (c0 c1 : raw_code A) (k0 k1 : A -> raw_code B) h :
  completed_run c0 (F h) = dmargin (tw_pair F) (completed_run c1 h) ->
  (forall x s, completed_run (k0 x) (F s) =
    dmargin (tw_pair F) (completed_run (k1 x) s)) ->
  completed_run (bind c0 k0) (F h) =
    dmargin (tw_pair F) (completed_run (bind c1 k1) h).
Proof.
move=> hc hk.
rewrite !completed_run_bind hc dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[[x|] s] /=.
- exact: hk.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma lift_heap_unit (F : heap -> heap) {A : choiceType}
    (mu : {distr (A * heap) / Axioms.R}) :
  lift_heap (fun s => dunit (F s)) mu = dmargin (tw_pair F) mu.
Proof.
rewrite /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma completed_transport_link (F : heap -> heap) (G0 G1 : raw_package)
    (L : Locations) (I : Interface)
    (hget : forall h l, fhas L l -> get_heap (F h) l = get_heap h l)
    (hput : forall h l v, fhas L l -> F (set_heap h l v) = set_heap (F h) l v)
    (horacle : forall o x, fhas I o -> forall h,
      completed_run (resolve G0 o x) (F h) =
      dmargin (tw_pair F) (completed_run (resolve G1 o x) h))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L I c) h :
  completed_run (code_link c G0) (F h) =
  dmargin (tw_pair F) (completed_run (code_link c G1) h).
Proof.
have hk : (\dlet_(s <- dunit (F h)) completed_run (code_link c G0) s) =
    lift_heap (fun s => dunit (F s)) (completed_run (code_link c G1) h).
{ eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
    (I := I) (K := fun s => dunit (F s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    exact: hget.
  - move=> s l v hl.
    by rewrite dmarginE dlet_unit_ext hput.
  - by [].
  - move=> o x ho s _.
    by rewrite dlet_unit_ext lift_heap_unit horacle.
  - by move=> o x ho s _ out hout.
  - exact: vc.
  - by []. }
by rewrite dlet_unit_ext lift_heap_unit in hk.
Qed.
