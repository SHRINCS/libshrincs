(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_numeric

    The finite-slice absence estimate gives the signed DSPR bound.
    These inequalities keep every domain size symbolic. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import reals.

Import GRing.Theory Num.Theory Order.POrderTheory Order.TotalTheory.
#[local] Open Scope ring_scope.

Lemma dspr_bernoulli (a : Axioms.R) n :
  0 <= a -> 1 + n%:R * a <= (1 + a) ^+ n.
Proof.
move=> ha; elim: n => [|n ih]; first by rewrite expr0 mul0r addr0.
rewrite exprS -natr1.
apply: le_trans (_ : (1+a) * (1+n%:R*a) <= _).
- have -> : (1+a) * (1+n%:R*a) = (1+(n%:R+1)*a) + n%:R*a*a by ring.
  by rewrite lerDl !mulr_ge0 ?ler0n.
- apply: ler_wpM2l ih; by rewrite addr_ge0.
Qed.

Lemma dspr_power_gap (a : Axioms.R) k d :
  0 <= a -> a <= 1 -> a ^+ k - a ^+ (k+d) <= d%:R * (1-a).
Proof.
move=> ha ha1; elim: d => [|d ih]; first by rewrite addn0 subrr mul0r.
have hnon : 0 <= 1-a by rewrite subr_ge0.
have hone : a ^+ (k+d) <= 1 by apply: exprn_ile1.
have he : a ^+ k - a ^+ (k+d.+1) =
    (a ^+ k - a ^+ (k+d)) + a ^+ (k+d) * (1-a).
{ rewrite addnS exprS; ring. }
rewrite he -natr1 mulrDl mul1r.
apply: lerD ih _.
by rewrite -{2}[1-a]mul1r; apply: ler_wpM2r.
Qed.

Lemma dspr_signed_shift (r s e : Axioms.R) :
  r - s <= e -> 2*s <= 1 -> 2*r - 1 <= 2*e.
Proof.
move=> hr hs.
have he : 2*r-1 = 2*(r-s)+(2*s-1) by ring.
rewrite he -[2*e]addr0.
apply: lerD.
- by apply: ler_wpM2l hr; rewrite ler0n.
- by rewrite subr_le0.
Qed.

Lemma dspr_absence_half N :
  (1 < N)%nat -> (1 - 1 / N%:R) ^+ (N-1) <= 1 / 2 :> Axioms.R.
Proof.
move=> hN.
have hN1 : (1 <= N)%nat := ltnW hN.
have hmpos : 0 < (N-1)%:R :> Axioms.R by rewrite ltr0n subn_gt0.
have hnpos : 0 < N%:R :> Axioms.R by rewrite ltr0n; exact: leq_trans (leqnn 1) hN1.
have hm0 : (N-1)%:R != 0 :> Axioms.R by rewrite (gt_eqF hmpos).
have hn0 : N%:R != 0 :> Axioms.R by rewrite (gt_eqF hnpos).
have he : 1 + 1 / (N-1)%:R = N%:R / (N-1)%:R :> Axioms.R.
{ rewrite -{1}(divff hm0) -mulrDl natr1 subn1 prednK //. }
have hb := dspr_bernoulli (1/(N-1)%:R) (N-1).
rewrite mulrA mulr1 divff // he in hb.
have hb' : 2 <= (N%:R / (N-1)%:R) ^+ (N-1) :> Axioms.R.
{ apply: hb; by rewrite divr_ge0 ?ler0n. }
have hpos : 0 < (N%:R / (N-1)%:R) ^+ (N-1) :> Axioms.R.
{ exact: lt_le_trans (_ : 0 < 2) hb'. }
have ha : 1 - 1 / N%:R = (N-1)%:R / N%:R :> Axioms.R.
{ by rewrite natrB // mulrBl divff. }
rewrite ha -invf_div exprVn div1r lef_pV2 //.
by rewrite qualifE /=.
Qed.

Lemma dspr_absence_factor N :
  (0 < N)%nat -> 0 <= (1 - 1 / N%:R : Axioms.R) <= 1.
Proof.
move=> hN; apply/andP; split.
- rewrite subr_ge0 div1r invf_le1 ?ltr0n // ler1n; exact: hN.
- by rewrite lerBlDr lerDl divr_ge0 ?ler0n.
Qed.

Lemma dspr_signed_absence_bound N k d :
  (1 < N)%nat -> (N-1 <= k+d)%nat ->
  2 * (1 - 1 / N%:R) ^+ k - 1 <= 2 * d%:R / N%:R :> Axioms.R.
Proof.
move=> hN hk.
have hn : (0 < N)%nat := ltnW hN.
case/andP: (dspr_absence_factor N hn) => ha ha1.
have hs : (1-1/N%:R) ^+ (k+d) <= 1/2 :> Axioms.R.
{ apply: le_trans (_ : (1-1/N%:R) ^+ (N-1) <= _).
  - exact: (ler_wiXn2l ha ha1 hk).
  - exact: dspr_absence_half.
}
have hs' : 2 * (1-1/N%:R) ^+ (k+d) <= 1 :> Axioms.R.
{ move: hs; rewrite ler_pdivlMr // mulrC; by []. }
have he : 1 - (1-1/N%:R) = 1/N%:R :> Axioms.R by ring.
have hg := dspr_power_gap (1-1/N%:R) k d ha ha1.
rewrite he mulrA mulr1 in hg.
have hb := dspr_signed_shift _ _ _ hg hs'.
by rewrite mulrA in hb.
Qed.

Definition dspr_U (N d : nat) : Axioms.R :=
  Num.max 0 (2 * (1-1/N%:R) ^+ (N-1-d) - 1).

Lemma dspr_U_linear N d :
  (1 < N)%nat -> dspr_U N d <= 2 * d%:R / N%:R.
Proof.
move=> hN; rewrite /dspr_U ge_max; apply/andP; split.
- by rewrite divr_ge0 ?mulr_ge0 ?ler0n.
- apply: dspr_signed_absence_bound hN _.
  by rewrite addnC -leq_subLR.
Qed.

Lemma dspr_U_one N d : (1 < N)%nat -> dspr_U N d <= 1.
Proof.
move=> hN; rewrite /dspr_U ge_max; apply/andP; split; first by [].
case/andP: (dspr_absence_factor N (ltnW hN)) => ha ha1.
have hp : (1-1/N%:R) ^+ (N-1-d) <= 1 :> Axioms.R by apply: exprn_ile1.
have hh : 2 * (1-1/N%:R) ^+ (N-1-d) <= 2 :> Axioms.R.
{ rewrite -{2}[2]mulr1; apply: ler_wpM2l hp; by []. }
by rewrite lerBlDr; exact: hh.
Qed.

Lemma dspr_U_bound N d :
  (1 < N)%nat -> dspr_U N d <= Num.min 1 (2 * d%:R / N%:R).
Proof.
move=> hN; rewrite le_min; apply/andP; split.
- exact: dspr_U_one.
- exact: dspr_U_linear.
Qed.
