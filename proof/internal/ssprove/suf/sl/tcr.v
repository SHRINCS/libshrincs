(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.tcr

    A target-collision hop with arbitrary terminal freshness. The old
    simulation is used on its original handlers, with the log change
    synchronized once at the last call. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.lib Require Import chain.core.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  sampling.tcr_service sampling.kprog sampling.rhl_eq sampling.hop sampling.hop_gen
  sampling.hop_resolve sampling.hop_perfect ud.wots_branch.
From Shrincs.internal.ssprove.suf.sl Require Import recheck filtered.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_tcr_with allow hop hok hedged q_s K :=
  slh_recheck (R_slh_tcr hop hok hedged q_s K) erefl allow.

Local Opaque slh_sample_keys slh_secret_schedule slh_model_root slh_model_sign
  slh_filtered_game R_slh_tcr slh_gen_body slh_tcr_gen slh_sign_body
  slh_filtered_check slh_tcr_check slh_hybrid smtcr.SMTCR_game.

Lemma slh_tcr_log_stable hop : slh_log_stable (slh_hop_inv hop).
Proof.
  split.
  - apply: slh_hop_inv_get. by fmap_solve.
  - move=> log. apply: slh_hop_inv_put. reflexivity.
Qed.

Lemma slh_tcr_with_perfect allow hop hok hedged q_s K bit :
  perfect slh_interface
    (slh_filtered_with allow hedged q_s (slh_hybrid hop K bit))
    (slh_tcr_with allow hop hok hedged q_s K ∘
      smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit).
Proof.
  unfold slh_filtered_with, slh_tcr_with.
  eapply (slh_recheck_reduction _ _ _ _ _ _ (slh_hop_inv hop)).
  - change (fseparate slh_locations slh_service_locs). by fmap_solve.
  - change (Invariant slh_locations (unionm slh_locations slh_service_locs)
      (slh_hop_inv hop)).
    cbv beta delta [slh_hop_inv].
    ssprove_invariant.
    by cbv beta delta [slh_hop_rel].
  - exact: slh_tcr_log_stable.
  - move=> id S T x hin.
    rewrite resolve_link.
    fmap_invert hin.
    + case: x. exact: slh_hop_gen_sim.
    + have hs := slh_hop_sign_sim hop hok hedged q_s K x
        (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop) bit).
      apply: (rhl_eq_l _ _ _ _ _
        (slh_sign_resolve hedged q_s (slh_hybrid hop K bit) x)).
      exact: (rhl_eq_l _ _ _ _ _ (esym (slh_sign_resolve hedged q_s K x)) hs).
    + exact: slh_hop_check_sim.
Qed.

#[local] Open Scope ring_scope.

Lemma slh_tcr_with_bound allow hop hok hedged q_s K (A : adversary slh_interface) :
  Pr' (A ∘ slh_filtered_with allow hedged q_s K)%sep true <=
  Pr' (A ∘ slh_filtered_with allow hedged q_s (slh_hybrid hop K false))%sep true +
  AdvOf (smtcr.SMTCR_game shrincs_thf (hop_cls hop) (hop_p hop))
    (A ∘ slh_tcr_with allow hop hok hedged q_s K)%sep.
Proof.
  have he := slh_tcr_with_perfect allow hop hok hedged q_s K true.
  rewrite slh_hybrid_true in he.
  have h := pr_le_adv (slh_filtered_with allow hedged q_s K)
    (slh_filtered_with allow hedged q_s (slh_hybrid hop K false)) A.
  rewrite (Adv_perfect_l he) (Adv_perfect_r
    (slh_tcr_with_perfect allow hop hok hedged q_s K false)) in h.
  rewrite Adv_reduction in h.
  exact h.
Qed.
