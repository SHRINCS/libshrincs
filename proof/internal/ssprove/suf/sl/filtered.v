(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.filtered

    Evaluate arbitrary freshness predicates under the same prefix
    distribution. This gives both the exact WOTS/FORS split and
    monotonicity of terminal filters for repeated messages. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.lib Require Import toolkit.probability.
From Shrincs.internal.ssprove.slh Require Import fors.cover fors.filtered_pr
  sampling.hop_resolve.
From Shrincs.internal.ssprove.suf.sl Require Import router recheck terminal.
From extructures Require Import fperm.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_filtered_with allow hedged q_s K :=
  slh_recheck (slh_filtered_game hedged q_s K) erefl allow.

Definition slh_accept_with (allow : slh_freshness) (K : slh_filter) : slh_acc_fn :=
  fun st log cand =>
    slh_accept K st (if allow log cand then [::] else [:: cand.1]) cand.

Lemma slh_recheck_dist allow hedged q_s K cand h :
  dfst (Pr_code (resolve (slh_filtered_with allow hedged q_s K)
    slh_check_op cand) h) =
  dfst (Pr_code (slh_acc_check_body (slh_accept_with allow K) cand) h).
Proof.
  rewrite /slh_filtered_with slh_recheck_check /slh_check_op slh_check_resolve.
  rewrite /slh_recheck_body Pr_code_get Pr_code_put.
  change (slh_filtered_check K cand) with (slh_acc_check_body (slh_accept K) cand).
  apply: distr_ext => z.
  rewrite !slh_acc_check_dist /slh_check_data.
  rewrite get_set_heap_neq; first reflexivity.
  rewrite get_set_heap_neq; first reflexivity.
  rewrite get_set_heap_eq.
  by case: (get_heap h slh_state_loc) => [st|] //; case: (get_heap h slh_done_loc).
Qed.

Lemma slh_recheck_pr allow hedged q_s LA c vc K :
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_with allow hedged q_s K)%sep true =
  Pr' (slh_canonical_forger LA c vc ∘
    slh_acc_game (slh_accept_with allow K) hedged q_s)%sep true.
Proof.
  pose A := (slh_canonical_forger LA c vc : nom_package).
  pose G := slh_filtered_with allow hedged q_s K.
  pose F := slh_acc_game (slh_accept_with allow K) hedged q_s.
  pose pi := fresh (G : nom_package) A.
  have hd : disj (pi ∙ A) (G : nom_package) by rewrite disjC; exact: fresh_disjoint.
  have hf : disj (pi ∙ A) (F : nom_package) := hd.
  rewrite (slh_canonical_pr LA c vc G pi hd) (slh_canonical_pr LA c vc F pi hf)
    !slh_measure_link.
  have he : code_link (pi ∙ c) G = code_link (pi ∙ c) F.
  { apply: code_link_resolve_eq (@mcode_valid LA slh_prefix _ pi c vc) _.
    move=> o ho x.
    rewrite /G /slh_filtered_with (slh_recheck_prefix _ _ _ _ _ ho).
    by fmap_invert ho; rewrite /F /slh_acc_game /slh_filtered_game /resolve /=
      !coerce_kleisliE. }
  rewrite he !Pr_code_bind !dfst_dlet_commut.
  apply: eq_dlet_at => p.
  by rewrite /F shrincs_sl_check_link /G slh_recheck_dist.
Qed.

Lemma slh_filtered_with_pr allow hedged q_s LA c vc :
  exists M : {distr slh_data / Axioms.R}, forall K,
    Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_with allow hedged q_s K)%sep true =
    \P_[M] (fun d => slh_accept_with allow K d.1.1 d.1.2 d.2).
Proof.
  have [M h] := slh_acc_pr_ex hedged q_s LA c vc.
  exists M => K.
  by rewrite slh_recheck_pr h.
Qed.

#[local] Open Scope ring_scope.

Lemma slh_filtered_with_split allow hedged q_s LA c vc K W :
  let prob := fun F =>
    Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_with allow hedged q_s F)%sep true in
  prob K = prob (slh_and K W) + prob (slh_andn K W).
Proof.
  cbv zeta.
  have [M hM] := slh_filtered_with_pr allow hedged q_s LA c vc.
  rewrite !hM.
  pose f := fun F (d : slh_data) => slh_accept_with allow F d.1.1 d.1.2 d.2.
  have e : \P_[M] (f K) = \P_[M] [predU f (slh_and K W) & f (slh_andn K W)].
  { apply: eq_pr => d.
    rewrite /in_mem /= /f /slh_accept_with slh_accept_and slh_accept_andn.
    by case: (slh_accept K _ _ _); case: (W _ _ _ _). }
  rewrite e pr_or.
  have e0 : \P_[M] [predI f (slh_and K W) & f (slh_andn K W)] = 0.
  { rewrite -(pr_pred0 M).
    apply: eq_pr => d.
    rewrite /in_mem /= /f /slh_accept_with slh_accept_and slh_accept_andn.
    by case: (slh_accept K _ _ _); case: (W _ _ _ _). }
  by rewrite e0 subr0.
Qed.

Lemma slh_filtered_with_mono allow hedged q_s LA c vc (K K' : slh_filter) :
  (forall keys pk cm sg, K' keys pk cm sg -> K keys pk cm sg) ->
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_with allow hedged q_s K')%sep true <=
  Pr' (slh_canonical_forger LA c vc ∘ slh_filtered_with allow hedged q_s K)%sep true.
Proof.
  move=> hKK.
  have [M hM] := slh_filtered_with_pr allow hedged q_s LA c vc.
  rewrite !hM.
  apply: le_in_pr => d _.
  rewrite /in_mem /= /slh_accept_with /slh_accept => /andP [ha hk'].
  apply/andP; split => //.
  exact: hKK.
Qed.
