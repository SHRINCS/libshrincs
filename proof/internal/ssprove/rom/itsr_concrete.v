(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_concrete

    Binomial moment bounds for the concrete ITSR search and pull terms.
    Large powers of two stay symbolic; only the ten-coordinate coefficient
    polynomials require finite arithmetic. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.rom Require Import itsr_numeric.
From mathcomp Require Import reals distr realsum.

Import itsr_numeric GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Lemma itsr_ffact_le_exp n m : (n ^_ m <= n ^ m)%nat.
Proof.
elim: m => [|m ih]; first by rewrite ffactn0 expn0.
rewrite ffactnSr expnS (mulnC n (n ^ m)%nat).
exact: leq_mul ih (leq_subr m n).
Qed.

Lemma itsr_binomial_ffact_moment (theta : Axioms.R) m p :
  \sum_(0 <= g < p.+1)
    ('C(p, g))%:R * theta ^+ g * (1 - theta) ^+ (p - g) *
    (g ^_ m)%:R = (p ^_ m)%:R * theta ^+ m.
Proof.
elim: m p => [|m ih] p.
- rewrite ffactn0 expr0 !mulr1.
  under eq_bigr do rewrite ffactn0 mulr1.
  have hb := exprDn (1 - theta) theta p.
  rewrite subrK expr1n in hb.
  rewrite [RHS]hb big_mkord.
  apply: eq_bigr => i _.
  rewrite -mulr_natr.
  ring.
- case: p => [|p].
  + by rewrite big_nat1 !ffact0n /= mulr0 mul0r.
  + rewrite big_nat_recl // ffact0n /= mulr0 add0r ffactSS natrM exprS.
    rewrite [RHS]mulrACA -ih mulr_sumr.
    apply: eq_bigr => g _.
    rewrite ffactSS natrM exprS subSS.
    have hb := congr1 (fun n : nat => n%:R : Axioms.R)
      (mul_bin_diag p.+1 g).
    rewrite /= !natrM in hb.
    transitivity (g.+1%:R * 'C(p.+1, g.+1)%:R *
      (theta * theta ^+ g * (1 - theta) ^+ (p - g) * (g ^_ m)%:R));
      first ring.
    rewrite -hb.
    ring.
Qed.

Lemma itsr_stirling_small j m : (j < m)%nat -> stirling2 j m = 0%nat.
Proof.
elim: j m => [|j ih] [|m] //= h.
have hjm : (j < m)%nat by exact: h.
rewrite (ih m hjm) (ih m.+1) ?muln0 ?addn0 //.
exact: ltn_trans hjm (ltnSn m).
Qed.

Lemma itsr_ffact_mul n m :
  (n * n ^_ m = m * n ^_ m + n ^_ m.+1)%nat.
Proof.
case: (leqP m n) => h.
- by rewrite ffactnSr (mulnC m) -mulnDr subnKC // mulnC.
- by rewrite (ffact_small h) (ffact_small (ltn_trans h (ltnSn m)))
    !muln0 addn0.
Qed.

Lemma itsr_stirlingS j m :
  stirling2 j.+1 m.+1 = (m.+1 * stirling2 j m.+1 + stirling2 j m)%nat.
Proof. by []. Qed.

Lemma itsr_power_stirling n j :
  (n ^ j = \sum_(0 <= m < j.+1) stirling2 j m * n ^_ m)%nat.
Proof.
elim: j => [|j ih].
- by rewrite big_nat1 expn0 ffactn0.
- rewrite expnS ih big_distrr.
  transitivity (\sum_(0 <= m < j.+1)
    (m * stirling2 j m * n ^_ m + stirling2 j m * n ^_ m.+1))%nat.
  + apply: eq_bigr => m _.
    change (n * (stirling2 j m * n ^_ m) =
      m * stirling2 j m * n ^_ m + stirling2 j m * n ^_ m.+1)%nat.
    rewrite mulnCA itsr_ffact_mul mulnDr.
    by rewrite !mulnA (mulnC (stirling2 j m) m).
  + rewrite big_split [RHS]big_nat_recl //
      [stirling2 j.+1 0]/= mul0n add0n.
    under [RHS]eq_bigr do rewrite itsr_stirlingS mulnDl.
    rewrite big_split.
    congr (_ + _)%nat.
    transitivity (\sum_(0 <= m < j.+2) m * stirling2 j m * n ^_ m)%nat.
    * rewrite [RHS]big_nat_recr //
        (itsr_stirling_small j j.+1 (ltnSn j)) muln0 mul0n /=.
      by rewrite addn0.
    * by rewrite big_nat_recl // !mul0n /=.
Qed.

Lemma itsr_binomial_moment (theta : Axioms.R) j p :
  \sum_(0 <= g < p.+1)
    ('C(p, g))%:R * theta ^+ g * (1 - theta) ^+ (p - g) * g%:R ^+ j =
  \sum_(0 <= m < j.+1)
    (stirling2 j m)%:R * (p ^_ m)%:R * theta ^+ m.
Proof.
under eq_bigr do rewrite -natrX itsr_power_stirling natr_sum mulr_sumr.
rewrite exchange_big.
apply: eq_bigr => m _.
rewrite -[RHS]mulrA -itsr_binomial_ffact_moment mulr_sumr.
apply: eq_bigr => g _.
rewrite natrM.
ring.
Qed.

Lemma itsr_one_sub_power (x : Axioms.R) g :
  0 <= x -> x <= 1 -> 1 - (1 - x) ^+ g <= g%:R * x.
Proof.
move=> hx0 hx1.
elim: g => [|g ih]; first by rewrite expr0 subrr mul0r.
have he : 1 - (1 - x) ^+ g.+1 =
    (1 - (1 - x) ^+ g) + x * (1 - x) ^+ g.
{ rewrite exprS; ring. }
rewrite he -addn1 natrD mulrDl mul1r.
apply: lerD ih _.
apply: ler_piMr; first exact: hx0.
apply: exprn_ile1.
- by rewrite subr_ge0.
- by rewrite lerBlDr lerDl.
Qed.

Lemma itsr_inv_pow2_mul m n :
  inv_pow2 (m * n)%nat = inv_pow2 m ^+ n.
Proof. by rewrite /inv_pow2 expnM natrX exprVn. Qed.

Lemma itsr_inv_pow2_add m n :
  inv_pow2 (m + n)%nat = inv_pow2 m * inv_pow2 n.
Proof. by rewrite /inv_pow2 expnD natrM invfM. Qed.

Lemma itsr_pow2_cancel n m :
  ((2 ^ n)%nat)%:R * inv_pow2 (n + m)%nat = inv_pow2 m.
Proof.
rewrite itsr_inv_pow2_add /inv_pow2 mulrA mulfV ?mul1r //.
by rewrite pnatr_eq0 expn_eq0.
Qed.

Lemma itsr_inv_pow2_5 : inv_pow2 5 = (32 : Axioms.R)^-1.
Proof. by []. Qed.

Local Opaque inv_pow2.

Lemma Gamma_moment_bound j p :
  Gamma j p <=
    (\sum_(0 <= m < j.+1)
      (stirling2 j m)%:R * (p%:R * inv_pow2 45) ^+ m) *
    inv_pow2 (13 * j)%nat.
Proof.
apply: (le_trans (y :=
  (\sum_(0 <= g < p.+1)
    ('C(p, g))%:R * inv_pow2 45 ^+ g *
    (1 - inv_pow2 45) ^+ (p - g) * g%:R ^+ j) *
  inv_pow2 (13 * j)%nat)).
- rewrite /Gamma itsr_inv_pow2_mul mulr_suml.
  apply: ler_sum => g _.
  rewrite -[in leRHS]mulrA -exprMn.
  apply: ler_wpM2l.
  + apply: mulr_ge0; last by
      apply: exprn_ge0; rewrite subr_ge0 inv_pow2_le1.
    apply: mulr_ge0; first exact: ler0n.
    exact: exprn_ge0 (inv_pow2_ge0 _).
  + apply: lerXn2r.
    * change (0 <= 1 - (1 - inv_pow2 13) ^+ g).
      rewrite subr_ge0.
      apply: exprn_ile1.
      -- by rewrite subr_ge0 inv_pow2_le1.
      -- by rewrite lerBlDr lerDl inv_pow2_ge0.
    * change (0 <= g%:R * inv_pow2 13).
      apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0].
    * exact: (itsr_one_sub_power (inv_pow2 13) g
        (inv_pow2_ge0 _) (inv_pow2_le1 _)).
- rewrite itsr_binomial_moment.
  apply: ler_wpM2r; first exact: inv_pow2_ge0.
  apply: ler_sum => m _.
  rewrite exprMn mulrA.
  apply: ler_wpM2r; first exact: exprn_ge0 (inv_pow2_ge0 _).
  apply: ler_wpM2l; first exact: ler0n.
  by rewrite -natrX ler_nat itsr_ffact_le_exp.
Qed.

Definition itsr_moment_polynomial j (x : Axioms.R) :=
  \sum_(0 <= m < j.+1) (stirling2 j m)%:R * x ^+ m.

Fixpoint itsr_horner (cs : seq nat) (x : Axioms.R) : Axioms.R :=
  if cs is c :: cs' then c%:R + x * itsr_horner cs' x else 0.

Fixpoint itsr_horner_bound (cs : seq nat) : nat :=
  if cs is c :: cs' then (c + (itsr_horner_bound cs' %/ 32).+1)%nat else 0%nat.

Lemma itsr_horner_round n :
  n%:R / (32 : Axioms.R) <= (n %/ 32).+1%:R.
Proof.
rewrite ler_pdivrMr ?ltr0n // -natrM ler_nat.
apply: ltnW.
by rewrite -ltn_divLR.
Qed.

Lemma itsr_horner_boundP cs :
  itsr_horner cs (32 : Axioms.R)^-1 <= (itsr_horner_bound cs)%:R.
Proof.
elim: cs => [|c cs ih]; first exact: lexx.
change (c%:R + (32 : Axioms.R)^-1 * itsr_horner cs 32^-1 <=
  (c + (itsr_horner_bound cs %/ 32).+1)%nat%:R).
rewrite natrD.
apply: lerD (lexx _) _.
apply: (le_trans (y := (32 : Axioms.R)^-1 * (itsr_horner_bound cs)%:R)).
- apply: ler_wpM2l; first by rewrite invr_ge0 ler0n.
  exact: ih.
- rewrite mulrC.
  exact: itsr_horner_round.
Qed.

Lemma itsr_horner_sum (f : nat -> nat) a n (x : Axioms.R) :
  itsr_horner [seq f m | m <- iota a n] x =
  \sum_(0 <= m < n) (f (a + m)%nat)%:R * x ^+ m.
Proof.
elim: n a => [|n ih] a; first by rewrite big_geq.
change ((f a)%:R + x * itsr_horner [seq f m | m <- iota a.+1 n] x =
  \sum_(0 <= m < n.+1) (f (a + m)%nat)%:R * x ^+ m).
rewrite ih big_nat_recl // addn0 expr0 mulr1.
congr (_ + _).
rewrite mulr_sumr.
apply: eq_bigr => m _.
rewrite addSn addnS exprS.
ring.
Qed.

Definition itsr_moment_cap j : nat :=
  if j is j'.+1 then
    itsr_horner_bound [seq stirling2 j m | m <- iota 1 j]
  else 32%nat.

Lemma itsr_moment_small j :
  itsr_moment_polynomial j (32 : Axioms.R)^-1 <= (itsr_moment_cap j)%:R / 32.
Proof.
have he : itsr_moment_polynomial j (32 : Axioms.R)^-1 =
    itsr_horner [seq stirling2 j m | m <- iota 0 j.+1] 32^-1.
{ rewrite itsr_horner_sum /itsr_moment_polynomial.
  by apply: eq_bigr => m _; rewrite add0n. }
rewrite he.
clear he.
case: j => [|j].
- change ((1 : Axioms.R) + 32^-1 * 0 <= 32 / 32).
  by rewrite mulr0 addr0 divff // pnatr_eq0.
- change (0 + (32 : Axioms.R)^-1 *
    itsr_horner [seq stirling2 j.+1 m | m <- iota 1 j.+1] 32^-1 <=
    (itsr_horner_bound [seq stirling2 j.+1 m | m <- iota 1 j.+1])%:R / 32).
  rewrite add0r [in leRHS]mulrC.
  apply: ler_wpM2l; first by rewrite invr_ge0 ler0n.
  exact: itsr_horner_boundP.
Qed.

Lemma itsr_moment_cap10 : itsr_moment_cap 10 = 28%nat.
Proof. Timeout 20 by vm_compute. Qed.

Definition itsr_pull_coefficient m : nat :=
  \sum_(m <= v < 11)
    ('C(10, v) * stirling2 v m * itsr_moment_cap (10 - v))%nat.

Lemma itsr_pull_certificate :
  (itsr_horner_bound [seq itsr_pull_coefficient m | m <- iota 1 10] <= 8192)%nat.
Proof.
change (itsr_horner_bound
  [:: itsr_pull_coefficient 1; itsr_pull_coefficient 2;
      itsr_pull_coefficient 3; itsr_pull_coefficient 4;
      itsr_pull_coefficient 5; itsr_pull_coefficient 6;
      itsr_pull_coefficient 7; itsr_pull_coefficient 8;
      itsr_pull_coefficient 9; itsr_pull_coefficient 10] <= 8192)%nat.
rewrite /itsr_pull_coefficient !big_cons !big_nil.
Timeout 20 by vm_compute.
Qed.

Lemma itsr_challenge_mean p :
  (p <= 2 ^ 40)%nat -> p%:R * inv_pow2 45 <= inv_pow2 5.
Proof.
move=> hp.
rewrite -(itsr_pow2_cancel 40 5).
apply: ler_wpM2r; first exact: inv_pow2_ge0.
by rewrite ler_nat.
Qed.

Lemma itsr_moment_mono j (x y : Axioms.R) :
  0 <= x -> x <= y ->
  itsr_moment_polynomial j x <= itsr_moment_polynomial j y.
Proof.
move=> hx hxy.
have hy := le_trans hx hxy.
apply: ler_sum => m _.
apply: ler_wpM2l; first exact: ler0n.
exact: lerXn2r hx hy hxy.
Qed.

Lemma Gamma_cap j p :
  (p <= 2 ^ 40)%nat ->
  Gamma j p <= (itsr_moment_cap j)%:R / 32 * inv_pow2 (13 * j)%nat.
Proof.
move=> hp.
apply: le_trans (Gamma_moment_bound j p) _.
apply: ler_wpM2r; first exact: inv_pow2_ge0.
apply: (le_trans (y := itsr_moment_polynomial j (inv_pow2 5))).
- apply: itsr_moment_mono.
  + apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0].
  + exact: itsr_challenge_mean.
- rewrite itsr_inv_pow2_5.
  exact: itsr_moment_small.
Qed.

Lemma Gamma10_concrete p :
  (p <= 2 ^ 40)%nat -> Gamma 10 p <= inv_pow2 130.
Proof.
move=> hp.
apply: le_trans (Gamma_cap 10 p hp) _.
rewrite itsr_moment_cap10.
change ((28 : Axioms.R) / 32 * inv_pow2 130 <= inv_pow2 130).
apply: ler_piMl; first exact: inv_pow2_ge0.
by rewrite ler_pdivrMr ?ltr0n // mul1r ler_nat.
Qed.
