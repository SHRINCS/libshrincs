(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_probability

    Finite union bounds and averaging identities used to sum ITSR
    certificates conditional on their full digest tape. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Lemma itsr_pr_has (I : Type) (X : choiceType) (mu : {distr X / R})
    (E : I -> pred X) r :
  \P_[mu] (fun x => has (fun i => E i x) r) <=
    \sum_(i <- r) \P_[mu] (E i).
Proof.
elim: r=>[|i r ih].
- by rewrite big_nil pr_pred0.
- rewrite big_cons.
  apply: (le_trans (ler_pr_or (E i) (fun x => has (fun j => E j x) r) mu)).
  exact: lerD (lexx _) ih.
Qed.

Lemma itsr_pr_exists (I : finType) (X : choiceType) (mu : {distr X / R})
    (P : pred I) (E : I -> pred X) :
  \P_[mu] (fun x => [exists i, P i && E i x]) <=
    \sum_(i | P i) \P_[mu] (E i).
Proof.
have he x : [exists i, P i && E i x] =
    has (fun i => E i x) (filter P (enum I)).
{ apply/existsP/hasP.
  - move=>[i /andP [hp hi]]; exists i=>//; by rewrite mem_filter hp mem_enum.
  - move=>[i]; rewrite mem_filter=>/andP[hp _] hi; exists i; by rewrite hp hi. }
rewrite (eq_pr mu he).
have hb := itsr_pr_has I X mu E (filter P (enum I)).
move: hb; rewrite -big_enum enumT.
by [].
Qed.

Lemma itsr_pr_exists_all (I : finType) (X : choiceType) (mu : {distr X / R})
    (E : I -> pred X) :
  \P_[mu] (fun x => [exists i, E i x]) <= \sum_i \P_[mu] (E i).
Proof. exact: (itsr_pr_exists I X mu predT E). Qed.

Definition itsr_average (X : finType) (mu : {distr X / R}) (f : X -> R) :=
  \sum_x mu x * f x.

Lemma itsr_average_event (X : finType) (mu : {distr X / R}) (E : pred X) :
  itsr_average X mu (fun x => (E x)%:R) = \P_[mu] E.
Proof.
rewrite /itsr_average /pr psum_fin; apply: eq_bigr=>x _.
by rewrite ger0_norm ?mulr_ge0 ?ler0n ?ge0_mu // mulrC.
Qed.

Lemma itsr_average_bind (X : finType) (Y : choiceType) (mu : {distr X / R})
    (F : X -> {distr Y / R}) y :
  (\dlet_(x <- mu) F x) y = itsr_average X mu (fun x => F x y).
Proof.
rewrite dletE psum_fin /itsr_average; apply: eq_bigr=>x _.
by rewrite ger0_norm ?mulr_ge0 ?ge0_mu.
Qed.

Lemma itsr_averageD (X : finType) (mu : {distr X / R}) f g :
  itsr_average X mu (fun x => f x + g x) =
    itsr_average X mu f + itsr_average X mu g.
Proof.
by rewrite /itsr_average -big_split; apply: eq_bigr=>x _; rewrite mulrDr.
Qed.

Lemma itsr_averageZ (X : finType) (mu : {distr X / R}) c f :
  itsr_average X mu (fun x => c * f x) = c * itsr_average X mu f.
Proof.
rewrite /itsr_average big_distrr; apply: eq_bigr=>x _; exact: mulrCA.
Qed.

Lemma itsr_average_sum (X : finType) (mu : {distr X / R})
    (I : Type) (r : seq I) (P : pred I) (f : I -> X -> R) :
  itsr_average X mu (fun x => \sum_(i <- r | P i) f i x) =
    \sum_(i <- r | P i) itsr_average X mu (f i).
Proof.
rewrite /itsr_average; under eq_bigr do rewrite big_distrr.
exact: exchange_big.
Qed.

Lemma itsr_average_le (X : finType) (mu : {distr X / R}) f g :
  (forall x, f x <= g x) -> itsr_average X mu f <= itsr_average X mu g.
Proof.
move=>he; apply: ler_sum=>x _.
by rewrite ler_wpM2l ?ge0_mu.
Qed.

Lemma itsr_pr_constant_and (X : choiceType) (mu : {distr X / R}) b E :
  \P_[mu] (fun x => b && E x) = b%:R * \P_[mu] E.
Proof. case:b; by rewrite /= ?mul1r ?mul0r ?pr_pred0. Qed.

Lemma itsr_pr_bool (X : choiceType) (mu : {distr X / R}) E :
  (\dlet_(x <- mu) dunit (E x)) true = \P_[mu] E.
Proof.
rewrite -dmarginE pr_pred1 pr_dmargin; apply:eq_pr=>x.
change ((E x == true) = E x).
by case:(E x).
Qed.

Lemma itsr_pr_constant_le (X : choiceType) (mu : {distr X / R}) b :
  \P_[mu] (fun _ => b) <= b%:R.
Proof. case:b; [exact:le1_pr|by rewrite pr_pred0]. Qed.
