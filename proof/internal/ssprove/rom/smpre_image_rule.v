(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_image_rule

    A continuation rule accounts for the image-hit event and unused
    query allowance together, including completed aborts. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_invariant completion completed_invariant
  smpre smpre_cached smpre_shadow smpre_state smpre_image_state smpre_image_potential.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Rule.
Context (T : thf) (C : th_T T -> bool) (q N : nat).
Local Abbreviation pot := (image_potential T q N).
Local Abbreviation inv := (smpre_image_inv T C q).

Definition image_cont {A : choiceType} (F : option A * heap -> {distr bool / Axioms.R}) :=
  forall out, inv out.2 -> get_heap out.2 image_loc = false -> F out true <= pot out.2.

Definition image_rule {A : choiceType} (c : raw_code A) :=
  forall h, inv h -> get_heap h image_loc = false ->
  forall F : option A * heap -> {distr bool / Axioms.R}, image_cont F ->
  (\dlet_(out <- completed_run c h) F out) true <= pot h.

Lemma image_rule_ret {A : choiceType} (a : A) : image_rule (ret a).
Proof. move=> h hi hf F hF; rewrite /= dlet_unit_ext; exact: hF. Qed.

Lemma image_rule_bind {A B : choiceType} (c : raw_code A) (k : A -> raw_code B) :
  image_rule c -> (forall a, image_rule (k a)) -> image_rule (bind c k).
Proof.
move=> hc hk h hi hf F hF.
rewrite completed_run_bind dlet_dlet_ext.
apply: (hc h hi hf).
case=> [[a|] s] /= hs hb.
- exact: hk a s hs hb F hF.
- rewrite dlet_unit_ext; exact: hF (None, s) hs hb.
Qed.

Lemma image_rule_frame {A : choiceType} (c : raw_code A) :
  completed_preserves inv c ->
  (forall h out, out \in dinsupp (completed_run c h) ->
    get_heap out.2 image_loc = get_heap h image_loc /\ pot out.2 <= pot h) ->
  image_rule c.
Proof.
move=> hp he h hi hf F hF.
apply: dlet_support_le; first exact: image_potential_ge0.
move=> out hout.
have [hb hc] := he h out hout.
apply: le_trans (hF out (hp h hi out hout) _) hc.
by rewrite hb.
Qed.

Lemma image_rule_assert {A : choice_type} (b : bool) (c : raw_code A) :
  image_rule c -> image_rule (#assert b ;; c).
Proof.
move=> hc h hi hf F hF; rewrite completed_assert.
case: b; first exact: hc.
rewrite dlet_unit_ext; exact: hF (None, h) hi hf.
Qed.

Lemma image_rule_get {A : choiceType} (l : Location) (k : l -> raw_code A) :
  (forall x, image_rule (k x)) -> image_rule (getr l k).
Proof. by move=> hk h hi hf F hF; apply: hk. Qed.

Lemma image_rule_put {A : choiceType} (l : Location) (v : l) (c : raw_code A) :
  (forall h, inv h -> inv (set_heap h l v)) ->
  (forall h, get_heap (set_heap h l v) image_loc = get_heap h image_loc) ->
  (forall h, pot (set_heap h l v) <= pot h) ->
  image_rule c -> image_rule (putr l v c).
Proof.
move=> hi hf hp hc h hh hb F hF /=.
apply: le_trans (hc _ (hi h hh) _ F hF) (hp h).
by rewrite hf.
Qed.

Lemma image_rule_sample {A : choiceType} (op : Op) (k : op.π1 -> raw_code A) :
  (forall a, image_rule (k a)) -> image_rule (sampler op k).
Proof.
move=> hk h hi hf F hF /=; rewrite dlet_dlet_ext.
apply: dlet_support_le; first exact: image_potential_ge0.
case=> [a|] ha.
- exact: hk a h hi hf F hF.
- rewrite dlet_unit_ext; exact: hF (None, h) hi hf.
Qed.

Lemma image_rule_dist {D : choice_type} (d : dist D) : image_rule d.
Proof.
move: (prog_valid d) => vd.
induction vd as [a | o x k Ho Hk IH | l k Hl Hk IH |
  l v k Hl Hk IH | op k Hk IH].
- exact: image_rule_ret.
- exfalso; exact: fhas_empty Ho.
- exfalso; exact: fhas_empty Hl.
- exfalso; exact: fhas_empty Hl.
- exact: image_rule_sample IH.
Qed.

End Rule.

Lemma image_finite_sample_le (T : thf) N (hN : (0 < N)%nat)
    (enc : 'I_N -> th_N T) (henc : injective enc)
    (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2)
    (S : {fset th_N T}) (r : Axioms.R) (F : th_N T -> {distr bool / Axioms.R}) :
  0 <= r -> (forall y, y \notin S -> F y true <= r) ->
  (\dlet_(y <- Pr_fst (th_dN T)) F y) true <= (size S)%:R / N%:R + r.
Proof.
move=> hr hF.
have hb := finite_sample_split_le N hN (th_N T) (th_dN T) enc henc hu
  S r true F (fun _ => dnull) hr.
have hz : (\dlet_(_ <- Pr_fst (th_dN T)) (dnull : {distr bool / Axioms.R})) true = 0.
{ apply: dlet_at0 => y; exact: dnullE. }
rewrite hz subr0 in hb.
apply: le_trans (ler_norm _) (hb _).
move=> y hy; rewrite dnullE subr0 ger0_norm ?ge0_mu //.
exact: hF.
Qed.
