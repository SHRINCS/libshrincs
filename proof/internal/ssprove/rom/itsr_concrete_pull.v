(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_concrete_pull

    A quadratic bound for the ITSR pull polynomial below a finite query
    cutoff, and the resulting concrete classical random-oracle advantage. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr_numeric itsr_security itsr_concrete.
From mathcomp Require Import reals distr realsum.

Import itsr_numeric GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Lemma itsr_power_cancel n : ((2 ^ n)%nat)%:R * inv_pow2 n = 1.
Proof.
rewrite /inv_pow2 mulfV //.
by rewrite pnatr_eq0 expn_eq0.
Qed.

Local Opaque inv_pow2 Gamma itsr_moment_cap.

Lemma itsr_A_cap m p :
  (p <= 2 ^ 40)%nat ->
  A m p <= (m`!)%:R * (itsr_pull_coefficient m)%:R / 32 * inv_pow2 130.
Proof.
move=> hp.
rewrite /A /itsr_pull_coefficient natr_sum mulr_sumr !mulr_suml.
apply: ler_sum_nat => v /andP [hmv hv].
have hw : 0 <= ('C(10, v) * m`! * stirling2 v m)%:R *
    inv_pow2 (13 * v)%nat.
{ apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0]. }
apply: le_trans (ler_wpM2l hw (Gamma_cap (10 - v) p hp)) _.
have he : inv_pow2 (13 * v)%nat * inv_pow2 (13 * (10 - v))%nat =
    inv_pow2 130.
{ by rewrite -itsr_concrete.itsr_inv_pow2_add -mulnDr subnKC. }
rewrite -he !natrM le_eqVlt.
apply/orP; left; apply/eqP.
ring.
Qed.

Lemma itsr_pull_combinatorial d p m :
  ('C(d, m) * p ^_ m * m`! <= (d * p) ^ m)%nat.
Proof.
rewrite mulnAC bin_ffact expnMn.
exact: leq_mul (itsr_ffact_le_exp d m) (itsr_ffact_le_exp p m).
Qed.

Lemma itsr_pull_term d p m :
  (p <= 2 ^ 40)%nat ->
  ('C(d, m) * p ^_ m)%:R * inv_pow2 (173 * m)%nat * A m p <=
    (itsr_pull_coefficient m)%:R / 32 * inv_pow2 130 *
    (d%:R * p%:R * inv_pow2 173) ^+ m.
Proof.
move=> hp.
have hw : 0 <= ('C(d, m) * p ^_ m)%:R * inv_pow2 (173 * m)%nat.
{ apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0]. }
apply: le_trans (ler_wpM2l hw (itsr_A_cap m p hp)) _.
rewrite itsr_concrete.itsr_inv_pow2_mul.
set w := (itsr_pull_coefficient m)%:R / 32 * inv_pow2 130.
have heL : ('C(d, m) * p ^_ m)%:R * inv_pow2 173 ^+ m *
    (m`!%:R * (itsr_pull_coefficient m)%:R / 32 * inv_pow2 130) =
    ('C(d, m) * p ^_ m * m`!)%:R * (inv_pow2 173 ^+ m * w).
{ rewrite /w !natrM; ring. }
rewrite heL.
have heR : w * (d%:R * p%:R * inv_pow2 173) ^+ m =
    ((d * p) ^ m)%nat%:R * (inv_pow2 173 ^+ m * w).
{ rewrite natrX natrM !exprMn; ring. }
rewrite heR.
apply: ler_wpM2r.
- apply: mulr_ge0; first exact: exprn_ge0 (inv_pow2_ge0 _).
  rewrite /w.
  apply: mulr_ge0; last exact: inv_pow2_ge0.
  apply: divr_ge0; by rewrite ler0n.
- by rewrite ler_nat itsr_pull_combinatorial.
Qed.

Lemma itsr_horner_positive_sum (f : nat -> nat) n (x : Axioms.R) :
  \sum_(1 <= m < n.+1) (f m)%:R * x ^+ m =
    x * itsr_horner [seq f m | m <- iota 1 n] x.
Proof.
rewrite big_add1 itsr_horner_sum mulr_sumr.
apply: eq_bigr => m _.
rewrite add1n exprS.
ring.
Qed.

Lemma itsr_horner_ge0 cs (x : Axioms.R) :
  0 <= x -> 0 <= itsr_horner cs x.
Proof.
move=> hx.
elim: cs => [|c cs ih]; first exact: lexx.
change (0 <= c%:R + x * itsr_horner cs x).
apply: addr_ge0; first exact: ler0n.
exact: mulr_ge0 hx ih.
Qed.

Lemma itsr_horner_mono cs (x y : Axioms.R) :
  0 <= x -> x <= y -> itsr_horner cs x <= itsr_horner cs y.
Proof.
move=> hx hxy.
elim: cs => [|c cs ih]; first exact: lexx.
change (c%:R + x * itsr_horner cs x <= c%:R + y * itsr_horner cs y).
apply: lerD (lexx _) _.
apply: ler_pM.
- exact: hx.
- exact: itsr_horner_ge0.
- exact: hxy.
- exact: ih.
Qed.

Lemma itsr_budget_scale n m b :
  (b <= 2 ^ n)%nat -> b%:R * inv_pow2 (n + m)%nat <= inv_pow2 m.
Proof.
move=> hb.
rewrite -(itsr_pow2_cancel n m).
apply: ler_wpM2r; first exact: inv_pow2_ge0.
by rewrite ler_nat.
Qed.

Definition itsr_pull_rate d p := d%:R * p%:R * inv_pow2 173.

Lemma itsr_pull_rate_ge0 d p : 0 <= itsr_pull_rate d p.
Proof.
apply: mulr_ge0; last exact: inv_pow2_ge0.
by apply: mulr_ge0; exact: ler0n.
Qed.

Lemma itsr_pull_rate_small d p :
  (p <= 2 ^ 40)%nat -> (d <= 2 ^ 128)%nat ->
  itsr_pull_rate d p <= inv_pow2 5.
Proof.
move=> hp hd.
have hp' := itsr_budget_scale 40 133 p hp.
have hd' := itsr_budget_scale 128 5 d hd.
rewrite /itsr_pull_rate -mulrA.
apply: le_trans _ hd'.
apply: ler_wpM2l; first exact: ler0n.
exact: hp'.
Qed.

Lemma itsr_pull_polynomial_bound d p :
  (p <= 2 ^ 40)%nat ->
  Pull d p <= d.+1%:R *
    (itsr_pull_rate d p * inv_pow2 130 *
      (itsr_horner [seq itsr_pull_coefficient m | m <- iota 1 10]
        (itsr_pull_rate d p) / 32)).
Proof.
move=> hp.
rewrite /Pull.
apply: ler_wpM2l; first exact: ler0n.
set rho := itsr_pull_rate d p.
have he : rho * inv_pow2 130 *
    (itsr_horner [seq itsr_pull_coefficient m | m <- iota 1 10] rho / 32) =
    \sum_(1 <= m < 11)
      (itsr_pull_coefficient m)%:R / 32 * inv_pow2 130 * rho ^+ m.
{ transitivity ((\sum_(1 <= m < 11)
    (itsr_pull_coefficient m)%:R * rho ^+ m) * (inv_pow2 130 / 32)).
  - rewrite itsr_horner_positive_sum; ring.
  - rewrite mulr_suml.
    apply: eq_bigr => m _.
    ring. }
rewrite he.
apply: (le_trans (y := \sum_(1 <= m < (minn 10 (minn d p)).+1)
  (itsr_pull_coefficient m)%:R / 32 * inv_pow2 130 * rho ^+ m)).
- apply: ler_sum => m _.
  exact: itsr_pull_term.
- rewrite [in leRHS](big_cat_nat (n := (minn 10 (minn d p)).+1)).
  + by [].
  + exact: geq_minl.
  + apply: ler_wpDr.
    * apply: sumr_ge0 => m _.
      apply: mulr_ge0; last exact: exprn_ge0 (itsr_pull_rate_ge0 d p).
      apply: mulr_ge0; last exact: inv_pow2_ge0.
      apply: divr_ge0; by rewrite ler0n.
    * exact: lexx.
Qed.

Lemma itsr_pull_polynomial_small (x : Axioms.R) :
  0 <= x -> x <= inv_pow2 5 ->
  itsr_horner [seq itsr_pull_coefficient m | m <- iota 1 10] x / 32 <= 256.
Proof.
move=> hx hsmall.
rewrite ler_pdivrMr ?ltr0n // -natrM.
change (itsr_horner [seq itsr_pull_coefficient m | m <- iota 1 10] x <=
  (8192 : Axioms.R)).
apply: le_trans (itsr_horner_mono _ x (inv_pow2 5) hx hsmall) _.
rewrite itsr_inv_pow2_5.
apply: le_trans (itsr_horner_boundP _) _.
by rewrite ler_nat itsr_pull_certificate.
Qed.

(** The cutoff is needed because Pull is a polynomial of degree up to eleven. *)
Lemma Pull_concrete d p :
  (p <= 2 ^ 40)%nat -> (d <= 2 ^ 128)%nat ->
  Pull d p <= d.+1%:R * d%:R * inv_pow2 255.
Proof.
move=> hp hd.
apply: le_trans (itsr_pull_polynomial_bound d p hp) _.
rewrite -[in leRHS]mulrA.
apply: ler_wpM2l; first exact: ler0n.
have hw : 0 <= itsr_pull_rate d p * inv_pow2 130.
{ apply: mulr_ge0; [exact: itsr_pull_rate_ge0 | exact: inv_pow2_ge0]. }
have hpoly := itsr_pull_polynomial_small (itsr_pull_rate d p)
  (itsr_pull_rate_ge0 d p) (itsr_pull_rate_small d p hp hd).
apply: le_trans (ler_wpM2l hw hpoly) _.
have hc : inv_pow2 130 * (256 : Axioms.R) = inv_pow2 122.
{ rewrite mulrC.
  exact: (itsr_pow2_cancel 8 122). }
rewrite -mulrA hc (itsr_concrete.itsr_inv_pow2_add 133 122) mulrA.
apply: ler_wpM2r; first exact: inv_pow2_ge0.
rewrite /itsr_pull_rate -mulrA.
apply: ler_wpM2l; first exact: ler0n.
exact: (itsr_budget_scale 40 133 p hp).
Qed.

Lemma itsr_concrete_bound_small p q :
  (p <= 2 ^ 40)%nat -> (q <= 2 ^ 128)%nat ->
  shared_bound p q <= q%:R * inv_pow2 130 + q%:R ^+ 2 * inv_pow2 255.
Proof.
case: q => [|d] hp hq.
- by rewrite shared_bound_zero mul0r expr0n /= mul0r addr0.
- rewrite /shared_bound.
  apply: lerD.
  + apply: ler_wpM2l; first exact: ler0n.
    exact: Gamma10_concrete.
  + have hd : (d <= 2 ^ 128)%nat := leq_trans (leqnSn d) hq.
    apply: le_trans (Pull_concrete d p hp hd) _.
    apply: ler_wpM2r; first exact: inv_pow2_ge0.
    rewrite expr2.
    apply: ler_wpM2l; first exact: ler0n.
    by rewrite ler_nat.
Qed.

Lemma itsr_square_cutoff :
  ((2 ^ 128)%nat)%:R ^+ 2 * inv_pow2 255 = 2.
Proof.
rewrite -natrX -expnM.
change (((2 ^ 256)%nat)%:R * inv_pow2 255 = 2).
by rewrite expnS natrM -mulrA itsr_power_cancel mulr1.
Qed.

Lemma itsr_concrete_bound_large q :
  (2 ^ 128 <= q)%nat ->
  1 <= q%:R * inv_pow2 130 + q%:R ^+ 2 * inv_pow2 255.
Proof.
move=> hq.
apply: ler_wpDl.
- apply: mulr_ge0; [exact: ler0n | exact: inv_pow2_ge0].
- apply: (le_trans (y := (2 : Axioms.R))); first by rewrite ler1n.
  rewrite -itsr_square_cutoff.
  apply: ler_wpM2r; first exact: inv_pow2_ge0.
  apply: lerXn2r; try exact: ler0n.
  by rewrite ler_nat.
Qed.

Lemma itsr_advantage_le1 (G : bool -> nom_package) (A : nom_package) :
  AdvOf G A <= 1.
Proof.
rewrite AdvE /Pr'.
exact: norm_dist_le1.
Qed.

(** Above the cutoff the quadratic term alone is at least one, so the
    advantage bound holds for every query budget. *)
Theorem shrincs_itsr_rom_concrete p q (A : nom_package) :
  ValidPackage (loc A) (itsr_rom.I_ITSR_rom shrincs_itsr_khf) A_export A ->
  (p <= 2 ^ 40)%nat ->
  AdvOf (shrincs_itsr_rom_game p q) A <=
    q%:R * inv_pow2 130 + q%:R ^+ 2 * inv_pow2 255.
Proof.
move=> hA hp.
case: (leqP q (2 ^ 128)%nat) => hq.
- apply: le_trans (itsr_security.shrincs_itsr_rom_bound p q A hA) _.
  exact: (itsr_concrete_bound_small p q hp hq).
- apply: le_trans (itsr_advantage_le1 (shrincs_itsr_rom_game p q) A) _.
  exact: (itsr_concrete_bound_large q (ltnW hq)).
Qed.
