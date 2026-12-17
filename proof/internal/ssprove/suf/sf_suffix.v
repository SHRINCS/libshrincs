(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_suffix

    After grinding, charge the three public EU games at their original
    budgets. The final simulated CHECK always returns false. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra
  chain.pre_loops chain.pre_terminal.
From Shrincs.internal.ssprove.suf.grind Require Import experiment instances.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.chain_pre.reduction leaf.chain_pre.sampling leaf.chain_pre.hop
  leaf.grind.reduction leaf.grind.sampling leaf.grind.hop
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_inner sf_reductions sf_witness sf_compress sf_chain_tcr sf_chain_pre.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque sf_inner sf_prepared known_message_coll_filter
  r_compress_inv r_chain_tcr_inv r_chain_pre_inv.

Section Suffix.
Context (gate : sf_test).

Lemma sf_compress_perfect b :
  perfect I_known_message
    (known_message_coll_filter ∘ sf_prepared gate (if b then 1 else 2))
    ((known_message_coll_filter ∘ sf_R_compress gate) ∘
      SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64) b).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ r_compress_inv).
  - exact: (r_compress_inv_invariant (if b then 1 else 2) b).
  - rewrite /sf_R_compress.
    eapply sf_inner_sim.
    + exact: r_compress_gen_sim.
    + exact: r_compress_sign_sim.
    + exact: sf_compress_check_sim.
    + move=> arg.
      have /and3P[hh hp hg] := known_message_filter_request_outside arg.
      exact: r_compress_eval_sim hp.
Qed.

Lemma sf_compress_advantage (A : adversary I_known_message) :
  Adv (sf_prepared gate 1) (sf_prepared gate 2)
    (A ∘ known_message_coll_filter) =
  AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
    ((A ∘ known_message_coll_filter) ∘ sf_R_compress gate).
Proof.
  rewrite -Adv_reduction.
  rewrite (Adv_perfect_l (sf_compress_perfect true))
    (Adv_perfect_r (sf_compress_perfect false)).
  by rewrite Adv_reduction sep_link_assoc.
Qed.

Lemma sf_chain_tcr_perfect b :
  perfect I_known_message
    (known_message_coll_filter ∘ sf_prepared gate (if b then 2 else 3))
    ((known_message_coll_filter ∘ sf_R_chain_tcr gate) ∘
      SMTCR_game shrincs_thf wots_c_hash_class r_chain_tcr_budget b).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ r_chain_tcr_inv).
  - exact: (r_chain_tcr_inv_invariant (if b then 2 else 3) b).
  - rewrite /sf_R_chain_tcr.
    eapply sf_inner_sim.
    + exact: r_chain_tcr_gen_sim.
    + exact: r_chain_tcr_sign_sim.
    + exact: sf_chain_tcr_check_sim.
    + move=> arg.
      have /and3P[hh hp hg] := known_message_filter_request_outside arg.
      exact: r_chain_tcr_eval_sim hh.
Qed.

Lemma sf_chain_tcr_advantage (A : adversary I_known_message) :
  Adv (sf_prepared gate 2) (sf_prepared gate 3)
    (A ∘ known_message_coll_filter) =
  AdvOf (SMTCR_game shrincs_thf wots_c_hash_class r_chain_tcr_budget)
    ((A ∘ known_message_coll_filter) ∘ sf_R_chain_tcr gate).
Proof.
  rewrite -Adv_reduction.
  rewrite (Adv_perfect_l (sf_chain_tcr_perfect true))
    (Adv_perfect_r (sf_chain_tcr_perfect false)).
  by rewrite Adv_reduction sep_link_assoc.
Qed.

Lemma sf_chain_pre_perfect b :
  perfect I_known_message
    (known_message_coll_filter ∘ sf_prepared gate (if b then 3 else 4))
    ((known_message_coll_filter ∘ sf_R_chain_pre gate) ∘
      SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget b).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ r_chain_pre_inv).
  - exact: (r_chain_pre_inv_invariant (if b then 3 else 4) b).
  - rewrite /sf_R_chain_pre.
    eapply sf_inner_sim.
    + exact: r_chain_pre_gen_sim.
    + exact: r_chain_pre_sign_sim.
    + exact: sf_chain_pre_check_sim.
    + move=> arg.
      have /and3P[hh hp hg] := known_message_filter_request_outside arg.
      exact: r_chain_pre_eval_sim hh.
Qed.

Lemma sf_chain_pre_advantage (A : adversary I_known_message) :
  Adv (sf_prepared gate 3) (sf_prepared gate 4)
    (A ∘ known_message_coll_filter) =
  AdvOf (SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget)
    ((A ∘ known_message_coll_filter) ∘ sf_R_chain_pre gate).
Proof.
  rewrite -Adv_reduction.
  rewrite (Adv_perfect_l (sf_chain_pre_perfect true))
    (Adv_perfect_r (sf_chain_pre_perfect false)).
  by rewrite Adv_reduction sep_link_assoc.
Qed.

Lemma sf_false_perfect :
  perfect I_known_message
    (known_message_coll_filter ∘ sf_prepared gate 4)
    ((known_message_coll_filter ∘ R_chain_pre_false) ∘
      SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget false).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ r_chain_pre_inv).
  - exact: (r_chain_pre_inv_invariant 4 false).
  - eapply (sf_inner_sim (I_SMPRE shrincs_thf) r_chain_pre_gen
      r_chain_pre_false_check r_chain_pre_gen_valid (r_chain_pre_false_check_valid _)
      (ltac:(fmap_solve)) gate 4).
    + exact: r_chain_pre_gen_sim.
    + exact: r_chain_pre_sign_sim.
    + exact: sf_chain_pre_check_zero.
    + move=> arg.
      have /and3P[hh _ _] := known_message_filter_request_outside arg.
      exact: r_chain_pre_eval_sim hh.
Qed.

End Suffix.
