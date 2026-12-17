(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.ladder

    The stateless terms through ITSR. Pay the two message classes at
    each original target-collision hop and test equal-digit chains at
    the public chain cap in the real world. Only the WOTS branch then
    needs the position and final undetectability hybrids. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.lib Require Import chain.core.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.digest bridge.digits bridge.model bridge.table bridge.verify
  wots.classes wots.schedule wots.universe wots.chain_hop wots.pk_hop
  hypertree.layer hypertree.classify hypertree.forgery hypertree.merkle_extract
  fors.parse fors.nodes fors.classes fors.roots fors.leaf_hop fors.universe
  fors.roots_hop fors.tree fors.tree_hop fors.tree_wit fors.tree_hop_ok
  fors.tree_mem fors.accept_honest sampling.hop sampling.th_form
  sampling.tcr_service sampling.kprog.
From Shrincs.internal.ssprove.slh Require Import fors.branch fors.totality fors.real_split
  fors.branch_accept fors.coverage fors.filtered_pr sampling.hop_perfect.
From Shrincs.internal.ssprove.suf.sl Require Import provenance binding path chain xmss tower fors.
From Shrincs.internal.ssprove.slh Require Import fors.cover fors.sim_final.
From Shrincs.internal.ssprove.suf.sl Require Import router rigid.
From Shrincs.internal.ssprove.slh Require Import ud.games ud.wf ud.wots_branch
  ud.model ud.tables fors.filtered_itsr.
From Shrincs.internal.ssprove.suf.sl Require Import recheck filtered tcr charge cases wots.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Open Scope ring_scope.

Definition slh_strong_cover hedged q_s :=
  slh_cover_game slh_strong_acc hedged q_s (fun a w => a && ~~ w).

Definition slh_stateless_cost hedged q_s (A : nom_package) (residual : Axioms.R) :=
  slh_charge_both pk_hop pk_hop_ok hedged q_s slh_k0 A +
  (slh_charge_both slh_strong_tree slh_strong_tree_ok hedged q_s
    (slh_hybrid pk_hop slh_k0 false) A +
  (slh_wots_terms slh_allow_repeat hedged q_s A +
  (slh_charge_both slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s
    (slh_k2 slh_strong_k1) A +
  (slh_charge_both slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s
    (slh_k3 slh_strong_k1) A +
  (slh_charge slh_allow_repeat slh_strong_chain slh_strong_chain_ok hedged q_s
    (slh_k4 slh_strong_k1) A +
  (AdvOf (shrincs_itsr_game q_s) (A ∘ slh_itsr_reduction slh_strong_acc hedged q_s)%sep +
    residual)))))).

Lemma slh_stateless_cost_mono hedged q_s A x y :
  x <= y -> slh_stateless_cost hedged q_s A x <= slh_stateless_cost hedged q_s A y.
Proof. by rewrite /slh_stateless_cost !lerD2l. Qed.

Local Opaque slh_filtered_with slh_acc_game slh_canonical_forger slh_tcr_with
  slh_hybrid slh_cover_game slh_wots_terms slh_charge slh_charge_both
  slh_itsr_reduction shrincs_itsr_game.

Lemma slh_strong_wots hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_with slh_allow_repeat hedged q_s
      (slh_and slh_strong_k1 slh_wots_case))%sep true <=
  slh_wots_terms slh_allow_repeat hedged q_s (slh_canonical_forger LA c vc).
Proof.
  eapply le_trans; last exact: slh_wots_with_bound.
  apply: slh_filtered_with_mono => keys pk cm sg.
  move=> /andP [_ hw].
  apply: slh_wf_entry.
  move: hw. rewrite /slh_wots_case.
  by case: (shrincs_slh_forgery_case keys pk cm sg) => [[]|].
Qed.

Lemma slh_strong_fors_bound hedged q_s LA c vc :
  let A := slh_canonical_forger LA c vc in
  Pr' (A ∘ slh_filtered_with slh_allow_repeat hedged q_s
    (slh_k2 slh_strong_k1))%sep true <=
  slh_charge_both slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s
    (slh_k2 slh_strong_k1) A +
  (slh_charge_both slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s
    (slh_k3 slh_strong_k1) A +
  (slh_charge slh_allow_repeat slh_strong_chain slh_strong_chain_ok hedged q_s
    (slh_k4 slh_strong_k1) A +
  (AdvOf (shrincs_itsr_game q_s) (A ∘ slh_itsr_reduction slh_strong_acc hedged q_s)%sep +
    Pr' (A ∘ slh_strong_cover hedged q_s)%sep true))).
Proof.
  cbv zeta.
  pose A := slh_canonical_forger LA c vc.
  apply: le_trans (slh_charge_bound slh_fors_roots_hop slh_fors_roots_hop_ok
    hedged q_s LA c vc (slh_k2 slh_strong_k1)) _.
  rewrite addrC lerD2l.
  apply: le_trans (slh_charge_bound slh_fors_leaf_hop slh_fors_leaf_hop_ok
    hedged q_s LA c vc (slh_k3 slh_strong_k1)) _.
  rewrite addrC lerD2l.
  apply: le_trans (slh_tcr_with_bound slh_allow_repeat slh_strong_chain
    slh_strong_chain_ok hedged q_s (slh_k4 slh_strong_k1) A) _.
  rewrite addrC lerD2l.
  rewrite le_eqVlt. apply/orP; left; apply/eqP.
  exact: etrans (slh_recheck_pr slh_allow_repeat hedged q_s LA c vc slh_strong_fors)
    (slh_itsr_hop_acc slh_strong_acc hedged q_s LA c vc).
Qed.

Theorem slh_strong_ladder hedged q_s LA c vc :
  let A := slh_canonical_forger LA c vc in
  Pr' (A ∘ slh_acc_game (slh_repeat_accept slh_k0) hedged q_s)%sep true <=
  slh_stateless_cost hedged q_s A (Pr' (A ∘ slh_strong_cover hedged q_s)%sep true).
Proof.
  cbv zeta.
  pose A := slh_canonical_forger LA c vc.
  have he := slh_recheck_pr slh_allow_repeat hedged q_s LA c vc slh_k0.
  have hp := slh_charge_bound pk_hop pk_hop_ok hedged q_s LA c vc slh_k0.
  cbv zeta in hp.
  rewrite he in hp.
  have ht := slh_charge_bound slh_strong_tree slh_strong_tree_ok hedged q_s LA c vc
    (slh_hybrid pk_hop slh_k0 false).
  have hs := slh_filtered_with_split slh_allow_repeat hedged q_s LA c vc
    slh_strong_k1 slh_wots_case.
  have hf := slh_strong_fors_bound hedged q_s LA c vc.
  cbv zeta in ht, hs, hf.
  apply: le_trans (slh_chain_split hp ht hs hf) _.
  rewrite /slh_stateless_cost !lerD2l lerD2r.
  exact: slh_strong_wots.
Qed.
