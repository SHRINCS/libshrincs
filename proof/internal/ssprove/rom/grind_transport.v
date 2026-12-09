(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_transport

    Transport successful observations while retaining ordinary abort
    semantics. This is used for the raw game's exhaustion abort. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs.internal.ssprove.rom Require Import
  completion completed_invariant heap_erasure.
From mathcomp Require Import reals distr realsum.
Import PackageNotation.
#[local] Open Scope package_scope.

Lemma pr_assert (A : choice_type) b (c : raw_code A) h :
  Pr_code (#assert b ;; c) h = if b then Pr_code c h else dnull.
Proof.
case: b => //=.
by rewrite Pr_code_fail.
Qed.

Lemma completed_transport_pr {A : choiceType} (c0 c1 : raw_code A)
    (F : heap -> heap) h :
  completed_run c0 (F h) = dmargin (tw_pair F) (completed_run c1 h) ->
  Pr_code c0 (F h) = dmargin (tw_pair F) (Pr_code c1 h).
Proof.
move=> he; apply: distr_ext => z.
rewrite [LHS]pr_pred1 [RHS]pr_pred1 pr_dmargin.
rewrite -!completed_run_event he pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

Lemma pr_transport_bind {A B : choiceType} (F : heap -> heap)
    (c0 c1 : raw_code A) (k0 k1 : A -> raw_code B) h :
  Pr_code c0 (F h) = dmargin (tw_pair F) (Pr_code c1 h) ->
  (forall a s, Pr_code (k0 a) (F s) = dmargin (tw_pair F) (Pr_code (k1 a) s)) ->
  Pr_code (bind c0 k0) (F h) = dmargin (tw_pair F) (Pr_code (bind c1 k1) h).
Proof.
move=> hc hk.
rewrite !Pr_code_bind hc dlet_dmargin_ext dmargin_dlet_ext.
by apply: eq_dlet => -[a s]; apply: hk.
Qed.

Lemma pr_transport_frame (F : heap -> heap) L
    (hget : forall h l, fhas L l -> get_heap (F h) l = get_heap h l)
    (hput : forall h l v, fhas L l -> F (set_heap h l v) = set_heap (F h) l v)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  Pr_code c (F h) = dmargin (tw_pair F) (Pr_code c h).
Proof.
move: h.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH |
  l v k Hl Hk IH | op k Hk IH]; move=> h.
- by rewrite !Pr_code_ret dmarginE dlet_unit_ext.
- exfalso; exact: fhas_empty Ho.
- rewrite !Pr_code_get (hget h l Hl); exact: IH.
- rewrite !Pr_code_put -(hput h l v Hl); exact: IH.
- rewrite !Pr_code_sample dmargin_dlet_ext.
  by apply: eq_dlet => a; apply: IH.
Qed.

Lemma pr_transport_link (F : heap -> heap) (G0 G1 : raw_package)
    (L : Locations) (I : Interface) (P : heap -> Prop)
    (hget : forall h l, fhas L l -> get_heap (F h) l = get_heap h l)
    (hput : forall h l v, fhas L l -> F (set_heap h l v) = set_heap (F h) l v)
    (hinv : forall h l v, fhas L l -> P h -> P (set_heap h l v))
    (horacle : forall o x, fhas I o -> forall h, P h ->
      Pr_code (resolve G0 o x) (F h) =
      dmargin (tw_pair F) (Pr_code (resolve G1 o x) h))
    (hpres : forall o x, fhas I o -> completed_preserves P (resolve G1 o x))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L I c) h : P h ->
  Pr_code (code_link c G0) (F h) =
  dmargin (tw_pair F) (Pr_code (code_link c G1) h).
Proof.
move: h.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH |
  l v k Hl Hk IH | op k Hk IH]; move=> h hi.
- by rewrite /= !Pr_code_ret dmarginE dlet_unit_ext.
- cbn [code_link].
  rewrite !Pr_code_bind (horacle o x Ho h hi) dlet_dmargin_ext dmargin_dlet_ext.
  apply: distr_ext => z.
  apply: eq_in_dlet => // -[a s] hs z'.
  have hps : P s.
  { apply: (hpres o x Ho h hi (Some a, s)).
    by rewrite in_dinsupp completed_run_some -in_dinsupp. }
  by rewrite (IH a s hps).
- cbn [code_link].
  rewrite !Pr_code_get (hget h l Hl); exact: IH.
- cbn [code_link].
  rewrite !Pr_code_put -(hput h l v Hl).
  apply: IH; exact: hinv hi.
- cbn [code_link].
  rewrite !Pr_code_sample dmargin_dlet_ext.
  by apply: eq_dlet => a; apply: IH.
Qed.
