(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.completion

    Retain the heap on abort when comparing random-oracle transcripts.
    Completing each sampler records its missing mass as [None]; ordinary
    successful executions keep exactly their original probabilities. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability lossless.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Completion.
Context {A : choiceType} (mu : {distr A / Axioms.R}).

Definition complete_mass (x : option A) : Axioms.R :=
  (1 - dweight mu) * dunit None x + dmargin Some mu x.

Lemma complete_mass_ge0 x : 0 <= complete_mass x.
Proof.
rewrite /complete_mass addr_ge0 // mulr_ge0 // subr_ge0.
exact: le1_pr.
Qed.

Lemma complete_mass_summable : summable complete_mass.
Proof.
apply: summableD; last exact: summable_mu.
apply: summableZ.
exact: summable_mu.
Qed.

Lemma complete_mass_sum : PosSum.psum complete_mass = 1.
Proof.
have hc : 0 <= 1 - dweight mu by rewrite subr_ge0 le1_pr.
rewrite /complete_mass psumD //; try exact: summable_mu.
- by move=> x; rewrite mulr_ge0.
- apply: summableZ.
  exact: summable_mu.
- rewrite psumZ // -!pr_predT pr_dunit pr_dmargin mulr1.
  have -> : \P_[mu] [pred x | Some x \in predT] = dweight mu by [].
  exact: subrK.
Qed.

Lemma complete_mass_le1 : PosSum.psum complete_mass <= 1.
Proof. by rewrite complete_mass_sum. Qed.

Definition dcomplete : {distr (option A) / Axioms.R} :=
  @Distr Axioms.R _ complete_mass
    complete_mass_ge0 complete_mass_summable complete_mass_le1.

Lemma dcomplete_weight : dweight dcomplete = 1.
Proof. by rewrite pr_predT; exact: complete_mass_sum. Qed.

Lemma dcomplete_some x : dcomplete (Some x) = mu x.
Proof.
rewrite /dcomplete /= /complete_mass dunit1E /= mulr0 add0r.
rewrite dmarginE dletE.
transitivity ((\dlet_(a <- mu) dunit a) x).
- rewrite dletE.
  apply: eq_psum => a.
  by rewrite !dunit1E /=.
- exact: dlet_dunit_id.
Qed.

Lemma dcomplete_none : dcomplete None = 1 - dweight mu.
Proof.
rewrite /dcomplete /= /complete_mass dunit1E eqxx mulr1.
have -> : dmargin Some mu None = 0.
{ rewrite dmarginE.
  apply: dlet_at0 => x.
  by rewrite dunit1E. }
exact: addr0.
Qed.

End Completion.

Lemma dcomplete_bind_zero {A B : choiceType} (mu : {distr A / Axioms.R})
    (F : option A -> {distr B / Axioms.R}) z :
  F None z = 0 ->
  (\dlet_(x <- dcomplete mu) F x) z = (\dlet_(x <- mu) F (Some x)) z.
Proof.
move=> hz.
rewrite !dletE.
rewrite (reindex_psum_onto (P := isSome) (h := Some) (h' := id)).
- by case=> [x|] //=; rewrite hz mulr0 eqxx.
- by case.
- by [].
- apply: eq_psum => x.
  by rewrite dcomplete_some.
Qed.

Fixpoint completed_run {A : choiceType} (c : raw_code A) (h : heap) :
    {distr (option A * heap) / Axioms.R} :=
  match c with
  | ret x => dunit (Some x, h)
  | opr _ _ _ => dunit (None, h)
  | getr l k => completed_run (k (get_heap h l)) h
  | putr l v k => completed_run k (set_heap h l v)
  | sampler op k =>
      \dlet_(x <- dcomplete op.π2)
        match x with
        | Some a => completed_run (k a) h
        | None => dunit (None, h)
        end
  end.

Lemma completed_run_weight {A : choiceType} (c : raw_code A) :
  forall h, dweight (completed_run c h) = 1.
Proof.
induction c as [a | o x k IH | l k IH | l v k IH | op k IH]; move=> h /=.
- exact: pr_dunit.
- exact: pr_dunit.
- exact: IH.
- exact: IH.
- apply: dweight_dlet_one; first exact: dcomplete_weight.
  by case=> [a|]; [exact: IH | exact: pr_dunit].
Qed.

Lemma completed_run_some {A : choiceType} (c : raw_code A) :
  forall h a h', completed_run c h (Some a, h') = Pr_code c h (a, h').
Proof.
induction c as [v | o x k IH | l k IH | l v k IH | op k IH]; move=> h a h' /=.
- by rewrite Pr_code_ret !dunit1E !xpair_eqE /=.
- by rewrite Pr_code_call dunit1E /= dnullE.
- rewrite Pr_code_get.
  exact: IH.
- rewrite Pr_code_put.
  exact: IH.
- rewrite Pr_code_sample dcomplete_bind_zero.
  + by rewrite dunit1E /=.
  + rewrite !dletE.
    apply: eq_psum => x.
    by rewrite IH.
Qed.

Lemma completed_run_bind {A B : choiceType} (c : raw_code A)
    (k : A -> raw_code B) : forall h,
  completed_run (bind c k) h =
  \dlet_(out <- completed_run c h)
    match out.1 with
    | Some a => completed_run (k a) out.2
    | None => dunit (None, out.2)
    end.
Proof.
induction c as [v | o x k' IH | l k' IH | l v k' IH | op k' IH]; move=> h /=.
- by rewrite dlet_unit_ext.
- by rewrite dlet_unit_ext.
- exact: IH.
- exact: IH.
- rewrite dlet_dlet_ext.
  apply: eq_dlet.
  case=> [a|] /=; first exact: IH.
  by rewrite dlet_unit_ext.
Qed.

Lemma completed_run_event {A : choiceType} (c : raw_code A) h (E : pred (A * heap)) :
  \P_[completed_run c h] [pred out |
    if out.1 is Some a then E (a, out.2) else false] = \P_[Pr_code c h] E.
Proof.
rewrite /pr (reindex_psum_onto
  (P := fun out => isSome out.1) (h := fun out => (Some out.1, out.2))
  (h' := fun out => omap (fun a => (a, out.2)) out.1)).
- by case=> [[a|] h'] //=; rewrite mul0r eqxx.
- by case=> [[a|] h'].
- by case.
- apply: eq_psum => [[a h']] /=.
  by rewrite completed_run_some.
Qed.

Lemma completed_run_abort_zero {A : choiceType} (c : raw_code A) h :
  dweight (Pr_code c h) = 1 ->
  forall h', completed_run c h (None, h') = 0.
Proof.
move=> hc h'.
have he := completed_run_event c h predT.
have hs : \P_[completed_run c h] [pred out | isSome out.1] = 1.
{ rewrite -hc -he.
  reflexivity. }
have hz : \P_[completed_run c h] (predC [pred out | isSome out.1]) = 0.
{ by rewrite pr_predC completed_run_weight hs subrr. }
exact: (pr_eq0 hz (x := (None, h')) erefl).
Qed.

Lemma completed_run_lossless {A : choiceType} (c : raw_code A) h :
  dweight (Pr_code c h) = 1 ->
  completed_run c h = dmargin (fun out => (Some out.1, out.2)) (Pr_code c h).
Proof.
move=> hc.
apply: distr_ext => -[[a|] h'].
- rewrite completed_run_some dmarginE dletE.
  rewrite -(dlet_dunit_id (Pr_code c h) (a, h')) dletE.
  apply: eq_psum => [[x s]].
  by rewrite !dunit1E !xpair_eqE /=.
- rewrite (completed_run_abort_zero c h hc h') dmarginE.
  symmetry.
  apply: dlet_at0 => [[x s]].
  by rewrite dunit1E /=.
Qed.

Lemma completed_dist_bind {A B : choice_type} (d : dist A)
    (k : A -> raw_code B) h :
  LosslessCode d ->
  completed_run (x ← d ;; k x) h =
    \dlet_(x <- Pr_fst d) completed_run (k x) h.
Proof.
move=> hd.
have he : Pr_code d h = \dlet_(x <- Pr_fst d) dunit (x, h).
{ rewrite -{1}(bind_ret _ d) (Pr_code_fst (prog_valid d)).
  by apply: eq_dlet => x; rewrite Pr_code_ret. }
have hw : dweight (Pr_code d h) = 1.
{ rewrite he.
  apply: dweight_dlet_one; last by move=> x; rewrite pr_dunit.
  by rewrite pr_predT; exact: hd. }
rewrite completed_run_bind (completed_run_lossless d h hw).
apply: distr_ext => z.
rewrite dlet_dmargin /= he (dlet_dlet_ext (t := Pr_fst d)).
apply: eq_dlet_at => x.
by rewrite dlet_unit_ext.
Qed.

(** Equality of good observations in two completed executions suffices:
    all remaining probability mass, including aborted runs, is charged
    once to the bad event of the ideal execution. *)
Lemma completed_good_bound {A B : choiceType}
    (mu : {distr A / Axioms.R}) (nu : {distr B / Axioms.R})
    (bad0 E0 : pred A) (bad1 E1 : pred B) :
  dweight mu = 1 -> dweight nu = 1 ->
  \P_[mu] (predC bad0) = \P_[nu] (predC bad1) ->
  \P_[mu] [predI E0 & predC bad0] =
    \P_[nu] [predI E1 & predC bad1] ->
  `|\P_[mu] E0 - \P_[nu] E1| <= \P_[nu] bad1.
Proof.
move=> hm hn hg he.
have hb : \P_[mu] bad0 = \P_[nu] bad1.
{ rewrite !pr_predC hm hn in hg.
  exact: (subrI 1 hg). }
rewrite (prID E0 bad0) (prID E1 bad1) he.
rewrite opprD addrACA subrr addr0.
rewrite ler_norml.
apply/andP; split.
- rewrite lerNl opprB lerBlDr.
  apply: le_trans (_ : \P_[nu] [predI E1 & bad1] <= \P_[nu] bad1) _.
  + apply: subset_pr => x.
    by rewrite inE => /andP [].
  + by rewrite lerDl ge0_pr.
- rewrite lerBlDr.
  apply: le_trans (_ : \P_[mu] [predI E0 & bad0] <= \P_[mu] bad0) _.
  + apply: subset_pr => x.
    by rewrite inE => /andP [].
  + by rewrite hb lerDl ge0_pr.
Qed.

