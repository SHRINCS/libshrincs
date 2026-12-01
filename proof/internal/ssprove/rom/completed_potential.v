(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.completed_potential

    Lift an oracle probability potential through arbitrary adaptive code.
    No losslessness premise is imposed on the adversary. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs.internal.ssprove.rom Require Import
  completion completed_invariant smud_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Definition contracts (V : heap -> Axioms.R) {A : choiceType}
    (c : raw_code A) (h : heap) : Prop :=
  forall (F : option A * heap -> {distr bool / Axioms.R}),
    (forall out, F out true <= V out.2) ->
    (\dlet_(out <- completed_run c h) F out) true <= V h.

Lemma contracts_constant (V : heap -> Axioms.R) {A : choiceType}
    (c : raw_code A) h : 0 <= V h ->
  (forall out, out \in dinsupp (completed_run c h) -> V out.2 <= V h) ->
  contracts V c h.
Proof.
move=> hv hc F hf.
apply: dlet_support_le hv _ => out ho.
exact: le_trans (hf out) (hc out ho).
Qed.

Section Potential.
Context (G : raw_package) (I : Interface) (L : Locations).
Context (P : heap -> Prop) (V : heap -> Axioms.R).
Context (E : heap -> {distr bool / Axioms.R}).
Context (hv : forall h, 0 <= V h).
Context (he : forall h, P h -> E h true <= V h).
Context (hw : forall h l v, fhas L l -> P h -> P (set_heap h l v)).
Context (hvw : forall h l v, fhas L l -> V (set_heap h l v) = V h).
Context (hp : forall o x, fhas I o -> completed_preserves P (resolve G o x)).
Context (hc : forall o x, fhas I o -> forall h, P h -> contracts V (resolve G o x) h).

Lemma completed_potential_link {A : choiceType} (c : raw_code A)
    (vc : ValidCode L I c) h : P h ->
  (\dlet_(out <- completed_run (code_link c G) h) E out.2) true <= V h.
Proof.
move: h.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH |
  l v k Hl Hk IH | op k Hk IH]; move=> h hi.
- cbn [code_link completed_run].
  rewrite dlet_unit_ext /=.
  exact: he.
- cbn [code_link].
  rewrite completed_run_bind dlet_dlet_ext.
  set mu := completed_run (resolve G o x) h.
  set F := fun out : option (tgt o) * heap =>
    if out.1 is Some a then
      \dlet_(out' <- completed_run (code_link (k a) G) out.2) E out'.2
    else E out.2.
  have heq : (\dlet_(out <- mu)
      \dlet_(out' <- match out.1 with
        | Some a => completed_run (code_link (k a) G) out.2
        | None => dunit (None, out.2)
        end) E out'.2) = \dlet_(out <- mu) F out.
  { apply: eq_dlet => -[[a|] s] //=.
    by rewrite dlet_unit_ext. }
  rewrite heq.
  set F' := fun out => if out \in dinsupp mu then F out else dnull.
  have heq' : (\dlet_(out <- mu) F out) = \dlet_(out <- mu) F' out.
  { apply: distr_ext => z; apply: eq_in_dlet => // out ho z'.
    by rewrite /F' ho. }
  rewrite heq'.
  apply: (hc o x Ho h hi F') => out.
  rewrite /F'.
  case hout: (out \in dinsupp mu); last by rewrite dnullE; apply: hv.
  have hs := hp o x Ho h hi out hout.
  clear hout; case: out hs => [[a|] s] hs; rewrite /F /=.
  + exact: IH.
  + exact: he.
- cbn [code_link completed_run].
  exact: IH.
- cbn [code_link completed_run].
  rewrite -(hvw h l v Hl).
  apply: IH; exact: hw.
- cbn [code_link completed_run].
  rewrite dlet_dlet_ext.
  apply: dlet_support_le (hv h) _ => -[a|] ha /=.
  + exact: IH.
  + rewrite dlet_unit_ext /=; exact: he.
Qed.

End Potential.
