(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_witness_count

    Exact summation of candidate indices, pulled subsets, missing positions,
    and surjective assignments. The resulting sum is precisely Pull. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.rom Require Import
  itsr_numeric itsr_occupancy itsr_surjections itsr_witness_probability.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.
#[local] Open Scope set_scope.

Lemma itsr_sets_excluding_count (I : finType) (a : I) m :
  #|[pred B : {set I} | (a \notin B) && (#|B| == m)]| = 'C((#|I|).-1,m).
Proof.
have hc := @cards_draws I (~: [set a]) m.
rewrite cardsC1 in hc.
rewrite -hc; apply: eq_card => B.
rewrite !inE.
congr (_ && _).
apply/idP/subsetP.
- move=> ha i hi; rewrite !inE; apply/negP=>/eqP he.
  by move: hi; rewrite he (negbTE ha).
- move=> hs; apply/negP=> ha.
  have := hs a ha; by rewrite !inE eqxx.
Qed.

Lemma itsr_sum_large_sets (I : finType) m (w : nat -> R) :
  (\sum_(S : {set I} | (m <= #|S|)%nat) w #|S|) =
  \sum_(m <= v < (#|I|).+1) ('C(#|I|,v))%:R * w v.
Proof.
rewrite big_mkcond
  (itsr_sum_sets_by_size I (fun v => if (m <= v)%nat then w v else 0)).
rewrite [RHS](big_nat_widenl m 0) //.
rewrite big_mkord big_mkcond.
apply: eq_bigr => v _.
by case: (m <= v)%nat; rewrite ?mulr0.
Qed.

Definition itsr_set_type (I : finType) (S : {set I}) :=
  [the finType of {i : I | i \in S}].

Lemma itsr_set_type_card (I : finType) (S : {set I}) :
  #|itsr_set_type I S| = #|S|.
Proof. exact: card_sub. Qed.

Definition itsr_surjective (I X : finType) (f : {ffun I -> X}) :=
  [forall x : X, [exists i : I, f i == x]].

Lemma itsr_sum_surjections (I X : finType) (c : R) :
  (\sum_(f : {ffun I -> X} | itsr_surjective I X f) c) =
  (factorial (#|X|) * shrincs_itsr_bound.stirling2 (#|I|) (#|X|))%:R * c.
Proof.
rewrite sumr_const -mulr_natl.
congr (_ * _); congr (_%:R).
exact: itsr_surjection_count.
Qed.

Lemma itsr_inv_pow2_mul n m :
  shrincs_itsr_bound.inv_pow2 n ^+ m = shrincs_itsr_bound.inv_pow2 (n * m)%nat.
Proof. by rewrite /shrincs_itsr_bound.inv_pow2 exprVn -natrX -expnM. Qed.

Lemma itsr_inv_pow2_add n m :
  shrincs_itsr_bound.inv_pow2 n * shrincs_itsr_bound.inv_pow2 m =
  shrincs_itsr_bound.inv_pow2 (n + m)%nat.
Proof. by rewrite /shrincs_itsr_bound.inv_pow2 -invfM -natrM -expnD. Qed.

Definition itsr_assignment_sum q p (B : {set 'I_q}) :=
  \sum_(W : {set 'I_10} | (#|B| <= #|W|)%nat)
  \sum_(s : {ffun itsr_set_type _ W -> itsr_set_type _ B} |
    itsr_surjective _ _ s)
  shrincs_itsr_bound.inv_pow2 13 ^+ #|W| * shrincs_itsr_bound.Gamma (10 - #|W|) p.

Lemma itsr_assignment_sumE q p (B : {set 'I_q}) :
  itsr_assignment_sum q p B = shrincs_itsr_bound.A #|B| p.
Proof.
rewrite /itsr_assignment_sum.
under eq_bigr do
  rewrite itsr_sum_surjections !itsr_set_type_card itsr_inv_pow2_mul.
rewrite (itsr_sum_large_sets [the finType of 'I_10] (#|B|)
  (fun v => (factorial (#|B|) * shrincs_itsr_bound.stirling2 v (#|B|))%:R *
    (shrincs_itsr_bound.inv_pow2 (13 * v)%nat * shrincs_itsr_bound.Gamma (10-v) p))).
rewrite card_ord /shrincs_itsr_bound.A.
apply: eq_bigr => v _.
by rewrite !natrM !mulrA.
Qed.

Definition itsr_witness_sum d p :=
  \sum_(1 <= m < (minn 10 (minn d p)).+1)
  \sum_(a : 'I_d.+1)
  \sum_(B : {set 'I_d.+1} | (a \notin B) && (#|B| == m))
  (p ^_ m)%:R * shrincs_itsr_bound.inv_pow2 128 ^+ m *
    shrincs_itsr_bound.inv_pow2 45 ^+ m * itsr_assignment_sum d.+1 p B.

Lemma itsr_witness_sumE d p : itsr_witness_sum d p = shrincs_itsr_bound.Pull d p.
Proof.
rewrite /itsr_witness_sum /shrincs_itsr_bound.Pull mulr_sumr.
apply: eq_bigr => m _.
under eq_bigr => a _.
  under eq_bigr => B /andP [ha /eqP hB].
    rewrite itsr_assignment_sumE hB.
  over.
  rewrite sumr_const -mulr_natl itsr_sets_excluding_count card_ord.
over.
rewrite sumr_const -mulr_natl card_ord.
congr (_ * _).
rewrite !natrM.
have hpw : shrincs_itsr_bound.inv_pow2 128 ^+ m * shrincs_itsr_bound.inv_pow2 45 ^+ m =
    shrincs_itsr_bound.inv_pow2 (173 * m)%nat.
{ rewrite -exprMn itsr_inv_pow2_add itsr_inv_pow2_mul.
  by []. }
rewrite -!mulrA [shrincs_itsr_bound.inv_pow2 128 ^+ m * _]mulrA hpw.
by [].
Qed.
