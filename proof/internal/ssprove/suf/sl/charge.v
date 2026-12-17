(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.charge

    For each of the four original target classes, separate the previously
    attempted SLH messages from the rest. The latter pay the EU term.
    The former pay a binding term at the same cap. Add the probabilities
    back before the next hop, so no undetectability cost is duplicated. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.slh Require Import params sampling.hop sampling.hop_perfect
  fors.filtered_pr fors.cover.
From Shrincs.internal.ssprove.suf.sl Require Import recheck router filtered tcr.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_new_input : slh_freshness := fun log c => c.1 \notin log.
Definition slh_old_input : slh_freshness := fun log c => c.1 \in log.

#[local] Open Scope ring_scope.

Local Opaque slh_filtered_with slh_acc_game slh_canonical_forger
  slh_tcr_with slh_hybrid slh_dsa_verify slh_message_valid.

Lemma slh_charge_split hedged q_s LA c vc K :
  let prob := fun allow =>
    Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_with allow hedged q_s K)%sep true in
  prob slh_allow_repeat = prob slh_new_input + prob slh_old_input.
Proof.
  cbv zeta.
  have [M h] := slh_acc_pr_ex hedged q_s LA c vc.
  have ha := fun allow => etrans (slh_recheck_pr allow hedged q_s LA c vc K)
    (h (slh_accept_with allow K)).
  refine (etrans (ha slh_allow_repeat)
    (etrans _ (esym (f_equal2 (fun a b : Axioms.R => a + b) (ha slh_new_input) (ha slh_old_input))))).
  pose f := fun allow (d : slh_data) => slh_accept_with allow K d.1.1 d.1.2 d.2.
  have he : \P_[M] (f slh_allow_repeat) =
      \P_[M] [predU f slh_new_input & f slh_old_input].
  { apply: eq_pr => d.
    rewrite /in_mem /= /f /slh_accept_with /slh_allow_repeat /slh_new_input
      /slh_old_input.
    case: (d.2.1 \in d.1.2); rewrite /slh_accept !in_nil !in_cons !eqxx.
    all: by rewrite /= ?andbF ?andFb ?orbF. }
  rewrite he pr_or.
  have hz : \P_[M] [predI f slh_new_input & f slh_old_input] = 0.
  { rewrite -(pr_pred0 M).
    apply: eq_pr => d.
    rewrite /in_mem /= /f /slh_accept_with /slh_new_input /slh_old_input.
    case: (d.2.1 \in d.1.2); rewrite /slh_accept !in_nil !in_cons !eqxx.
    all: by rewrite /= ?andbF ?andFb ?orbF. }
  by rewrite hz subr0.
Qed.

Definition slh_charge allow hop hok hedged q_s K (A : nom_package) :=
  AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop))
    (A ∘ slh_tcr_with allow hop hok hedged q_s K)%sep.

Definition slh_charge_both hop hok hedged q_s K (A : nom_package) :=
  slh_charge slh_new_input hop hok hedged q_s K A +
  slh_charge slh_old_input hop hok hedged q_s K A.

Lemma slh_charge_bound hop hok hedged q_s LA c vc K :
  let A := slh_canonical_forger LA c vc in
  Pr' (A ∘ slh_filtered_with slh_allow_repeat hedged q_s K)%sep true <=
  Pr' (A ∘ slh_filtered_with slh_allow_repeat hedged q_s
    (slh_hybrid hop K false))%sep true +
  slh_charge_both hop hok hedged q_s K A.
Proof.
  cbv zeta.
  have he := slh_charge_split hedged q_s LA c vc K.
  have he' := slh_charge_split hedged q_s LA c vc (slh_hybrid hop K false).
  rewrite he he' /slh_charge_both addrACA.
  exact: lerD (slh_tcr_with_bound slh_new_input hop hok hedged q_s K
    (slh_canonical_forger LA c vc)) (slh_tcr_with_bound slh_old_input hop hok hedged q_s K
      (slh_canonical_forger LA c vc)).
Qed.
