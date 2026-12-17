(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_grind_hop

    The weak and strong games differ only at SCHECK. Restrict setup
    to SQUERY, SGETPP and EVAL so its existing coupling applies to
    either game. A changed counter is tested by the strong game. *)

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
  leaf.grind.state leaf.grind.reduction leaf.grind.sampling leaf.grind.hop
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_inner sf_reductions sf_grind sf_grind_check.
From Shrincs.internal.ssprove.slh Require Import fors.cover_hop.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Import stcrp_option.

Definition sf_grind_prefix :=
  [interface
    [ SQUERY ] : { tweak × bytes 32 ~> 'option (bytes 16 × 'nat) };
    [ SGETPP ] : { 'unit ~> bytes 16 };
    [ EVAL ] : { tweak × 'list ('word U8) ~> bytes 16 }
  ].

Lemma sf_grind_one_prefix L sp a md :
  ValidCode L sf_grind_prefix (r_grind_one sp a md).
Proof.
  rewrite /r_grind_one.
  eapply valid_bind; first by ssprove_valid.
  move=> answer.
  eapply valid_bind.
  - apply: r_grind_chains_valid.
    by fmap_solve.
  - move=> [sg ends]; ssprove_valid.
Qed.

Lemma sf_grind_batch_prefix L sp sd :
  ValidCode L sf_grind_prefix (r_grind_batch sp sd).
Proof.
  rewrite /r_grind_batch.
  elim: (shrincs_fxmss_schedule sp) => [|a ats ih].
  - exact: valid_ret.
  - cbn [query_list].
    eapply valid_bind; first exact: sf_grind_one_prefix.
    move=> entry; eapply valid_bind; first exact: ih.
    move=> entries; exact: valid_ret.
Qed.

Lemma sf_grind_gen_prefix sp sd :
  ValidCode prepared_leaf_locs sf_grind_prefix (r_grind_gen sp sd).
Proof. rewrite /r_grind_gen; ssprove_valid; exact: sf_grind_batch_prefix. Qed.

Lemma sf_grind_prefixE b {T : choiceType} (c : raw_code T) :
  ValidCode prepared_leaf_locs sf_grind_prefix c ->
  code_link c (fxmss_grind_strong_game (2 ^ 64) b) =
  code_link c (fxmss_grind_game (2 ^ 64) b).
Proof.
  move=> vc; apply: code_link_resolve_eq vc _.
  move=> o ho x; fmap_invert ho; reflexivity.
Qed.

Local Opaque sf_inner sf_prepared known_message_coll_filter r_grind_inv.

Lemma sf_grind_perfect b :
  perfect I_known_message
    (known_message_coll_filter ∘ sf_prepared sf_new_input (if b then 0 else 1))
    ((known_message_coll_filter ∘ sf_R_grind sf_new_input) ∘
      fxmss_grind_strong_game (2 ^ 64) b).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ r_grind_inv).
  - exact: (r_grind_inv_invariant (if b then 0 else 1) b).
  - rewrite /sf_R_grind.
    eapply sf_inner_sim.
    + move=> sp sd; rewrite (sf_grind_prefixE _ _ (sf_grind_gen_prefix sp sd)).
      exact: r_grind_gen_sim.
    + move=> j; rewrite (sf_grind_prefixE _ _ (prepared_leaf_sign_valid sf_grind_prefix j)).
      exact: r_grind_sign_sim.
    + exact: sf_grind_check_sim.
    + move=> arg.
      have /and3P[hh hp hg] := known_message_filter_request_outside arg.
      exact (r_grind_eval_sim b _ hg).
Qed.

Lemma sf_grind_advantage (A : adversary I_known_message) :
  Adv (sf_prepared sf_new_input 0) (sf_prepared sf_new_input 1)
    (A ∘ known_message_coll_filter) =
  AdvOf (fxmss_grind_strong_game (2 ^ 64))
    ((A ∘ known_message_coll_filter) ∘ sf_R_grind sf_new_input).
Proof.
  rewrite -Adv_reduction.
  rewrite (Adv_perfect_l (sf_grind_perfect true))
    (Adv_perfect_r (sf_grind_perfect false)).
  by rewrite Adv_reduction sep_link_assoc.
Qed.
