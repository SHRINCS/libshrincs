(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_numeric

    Exact finite sums from the classical ITSR witness bound. Negative
    powers of two are reciprocals in R, never truncated natural powers.
    The SHRINCS parameters are h=45, k=10, t=2^13 and |K|=2^128. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Module itsr_numeric.

Definition inv_pow2 n : Axioms.R := ((2 ^ n)%nat)%:R^-1.

Fixpoint stirling2 (v m : nat) : nat :=
  match v, m with
  | 0, 0 => 1%nat
  | 0, _ => 0%nat
  | _, 0 => 0%nat
  | v'.+1, m'.+1 => (m'.+1 * stirling2 v' m'.+1 + stirling2 v' m')%nat
  end.

Definition Gamma (j p : nat) : Axioms.R :=
  \sum_(0 <= g < p.+1)
    ('C(p, g))%:R * inv_pow2 45 ^+ g * (1 - inv_pow2 45) ^+ (p - g) *
    (1 - (1 - inv_pow2 13) ^+ g) ^+ j.

Definition A (m p : nat) : Axioms.R :=
  \sum_(m <= v < 11)
    ('C(10, v) * m`! * stirling2 v m)%:R * inv_pow2 (13 * v)%nat *
    Gamma (10 - v) p.

Definition Pull (d p : nat) : Axioms.R :=
  d.+1%:R * \sum_(1 <= m < (minn 10 (minn d p)).+1)
    ('C(d, m) * p ^_ m)%:R * inv_pow2 (173 * m)%nat * A m p.

Definition shared_bound (p q : nat) : Axioms.R :=
  if q is d.+1 then q%:R * Gamma 10 p + Pull d p else 0.

Definition table6_bound (p q : nat) : Axioms.R :=
  q.+1%:R * Gamma 10 p + Pull q p.

Lemma inv_pow2_ge0 n : 0 <= inv_pow2 n.
Proof. by rewrite /inv_pow2 invr_ge0 ler0n. Qed.

Lemma inv_pow2_le1 n : inv_pow2 n <= 1.
Proof.
rewrite /inv_pow2 invf_le1 ?ler0n //.
- by rewrite ltr0n expn_gt0.
- by rewrite ler1n expn_gt0.
Qed.

Lemma inv_pow2_gt0 n : 0 < inv_pow2 n.
Proof. by rewrite /inv_pow2 invr_gt0 ltr0n expn_gt0. Qed.

Lemma Gamma_ge0 j p : 0 <= Gamma j p.
Proof.
apply: sumr_ge0 => g _.
apply: mulr_ge0.
- apply: mulr_ge0; last by apply: exprn_ge0; rewrite subr_ge0 inv_pow2_le1.
  apply: mulr_ge0; first exact: ler0n.
  exact: exprn_ge0 (inv_pow2_ge0 _).
- apply: exprn_ge0.
  rewrite subr_ge0.
  apply: exprn_ile1.
  + by rewrite subr_ge0 inv_pow2_le1.
  + by rewrite lerBlDr lerDl inv_pow2_ge0.
Qed.

Lemma A_ge0 m p : 0 <= A m p.
Proof.
apply: sumr_ge0 => v _.
apply: mulr_ge0; last exact: Gamma_ge0.
by apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0].
Qed.

Lemma Pull_ge0 d p : 0 <= Pull d p.
Proof.
apply: mulr_ge0; first exact: ler0n.
apply: sumr_ge0 => m _.
apply: mulr_ge0; last exact: A_ge0.
by apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0].
Qed.

Lemma Gamma_empty j : Gamma j 0 = (j == 0)%:R.
Proof.
rewrite /Gamma big_nat1 bin0 !expr0 !mulr1 !mul1r subrr expr0n.
by case: (j == 0).
Qed.

Lemma Pull_no_direct p : Pull 0 p = 0.
Proof. by rewrite /Pull min0n minn0 big_geq // mulr0. Qed.

Lemma Pull_no_challenge d : Pull d 0 = 0.
Proof. by rewrite /Pull !minn0 big_geq // mulr0. Qed.

Lemma shared_bound_zero p : shared_bound p 0 = 0.
Proof. by []. Qed.

Lemma Gamma_zero_positions p : Gamma 0 p = 1.
Proof.
rewrite /Gamma.
under eq_bigr do rewrite expr0 mulr1.
have hb := exprDn (1 - inv_pow2 45) (inv_pow2 45) p.
rewrite subrK expr1n in hb.
rewrite [RHS]hb big_mkord.
apply: eq_bigr => i _.
rewrite -mulr_natr.
ring.
Qed.

Lemma Gamma_le1 j p : Gamma j p <= 1.
Proof.
rewrite -(Gamma_zero_positions p) /Gamma.
apply: ler_sum => g _.
rewrite expr0 mulr1.
apply: ler_piMr.
- apply: mulr_ge0; last by apply: exprn_ge0; rewrite subr_ge0 inv_pow2_le1.
  apply: mulr_ge0; [exact: ler0n | exact: exprn_ge0 (inv_pow2_ge0 _)].
- apply: exprn_ile1.
  + rewrite subr_ge0; apply: exprn_ile1.
    * by rewrite subr_ge0 inv_pow2_le1.
    * by rewrite lerBlDr lerDl inv_pow2_ge0.
  + rewrite lerBlDr lerDl.
    apply: exprn_ge0.
    by rewrite subr_ge0 inv_pow2_le1.
Qed.

Lemma shared_bound_ge0 p q : 0 <= shared_bound p q.
Proof.
case: q => [|d]; first exact: lexx.
apply: addr_ge0; last exact: Pull_ge0.
by apply: mulr_ge0; [exact: ler0n | exact: Gamma_ge0].
Qed.

Lemma table6_bound_ge0 p q : 0 <= table6_bound p q.
Proof.
apply: addr_ge0; last exact: Pull_ge0.
by apply: mulr_ge0; [exact: ler0n | exact: Gamma_ge0].
Qed.

Lemma Pull_mono p d e : (d <= e)%nat -> Pull d p <= Pull e p.
Proof.
move=> hde.
have hlim : (minn 10 (minn d p) <= minn 10 (minn e p))%nat.
{ rewrite leq_min geq_minl /= leq_min.
  apply/andP; split.
  - apply: leq_trans (geq_minr _ _) _.
    exact: leq_trans (geq_minl _ _) hde.
  - exact: leq_trans (geq_minr _ _) (geq_minr _ _). }
rewrite /Pull.
apply: ler_pM; try exact: ler0n.
- apply: sumr_ge0 => m _.
  apply: mulr_ge0; last exact: A_ge0.
  by apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0].
- by rewrite ler_nat.
- rewrite [in leRHS](big_cat_nat (n := (minn 10 (minn d p)).+1)) //=.
  apply: (le_trans (y := \sum_(1 <= m < (minn 10 (minn d p)).+1)
    ('C(e, m) * p ^_ m)%:R * inv_pow2 (173 * m)%nat * A m p)).
  + apply: ler_sum => m _.
    apply: ler_wpM2r; first exact: A_ge0.
    apply: ler_wpM2r; first exact: inv_pow2_ge0.
    rewrite ler_nat leq_mul2r.
    apply/orP; right.
    exact: leq_bin2l hde.
  + apply: ler_wpDr.
    * apply: sumr_ge0 => m _.
      apply: mulr_ge0; last exact: A_ge0.
      by apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0].
    * exact: lexx.
Qed.

Lemma shared_bound_table6 p q : shared_bound p q <= table6_bound p q.
Proof.
case: q => [|d]; first exact: table6_bound_ge0.
rewrite /shared_bound /table6_bound.
apply: lerD.
- apply: ler_wpM2r; first exact: Gamma_ge0.
  by rewrite ler_nat.
- apply: Pull_mono.
  exact: leqnSn.
Qed.

End itsr_numeric.
