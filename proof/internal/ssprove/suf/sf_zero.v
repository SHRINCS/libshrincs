(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_zero

    A terminal forger cannot turn a failed final leaf check into
    success. This argument covers both a rejected outer candidate and
    a forwarded CHECK and works for any outer freshness test. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.stateful_rom
  toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra
  chain.pre_loops chain.pre_terminal.
From Shrincs.internal.ssprove.suf.grind Require Import experiment instances.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance bridge.adapter bound.canonical leaf.endpoints
  tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.chain_pre.reduction leaf.chain_pre.sampling leaf.chain_pre.hop
  leaf.grind.reduction leaf.grind.sampling leaf.grind.hop
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_inner sf_reductions sf_witness sf_suffix.
From mathcomp Require Import reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Import Order.POrderTheory GRing.Theory Num.Theory.
#[local] Open Scope ring_scope.

Lemma sf_ctx_forge_zero fresh (G : raw_package) cm sg h :
  (forall q h', dfst (Pr_code
    (resolve G (known_message_check, (leaf_opening_opening, 'bool)) q) h') true = 0) ->
  dfst (Pr_code (code_link (sf_ctx_forge fresh cm sg) G) h) true = 0.
Proof.
  move=> hz.
  rewrite /sf_ctx_forge code_link_bind.
  apply: sf_bind_zero => -[q|] h'.
  - cbn [code_link]. rewrite bind_ret. exact: hz.
  - by rewrite Pr_code_ret (dmargin_dunit (false, _) fst) dunit1E.
Qed.

Local Opaque R_chain_pre_false SMPRE_game known_message_coll_filter.

Lemma sf_false_terminal_zero Q fresh (A : nom_package) (hA : shrincs_fxmss_terminal A) :
  Pr' (A ∘
    (sf_R_known Q fresh ∘ known_message_coll_filter ∘ R_chain_pre_false ∘
      SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget false))%sep true = 0.
Proof.
  have hp : disj (R_chain_pre_false : nom_package)
      (SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget false : nom_package)
    by ssprove_separate_solve.
  rewrite -(share_link_sep_link hp).
  have hf : disj (known_message_coll_filter : nom_package)
      (R_chain_pre_false ∘ SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget
        false)%share
    by ssprove_separate_solve.
  rewrite -(share_link_sep_link hf).
  have hr : disj (sf_R_known Q fresh : nom_package)
      (known_message_coll_filter ∘ R_chain_pre_false ∘
        SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget false)%share
    by ssprove_separate_solve.
  rewrite -(share_link_sep_link hr).
  apply: shrincs_fxmss_terminal_zero hA _.
  move=> [cm sg] h.
  rewrite resolve_link /sf_R_known sf_forgeE.
  apply: sf_ctx_forge_zero => q h'.
  rewrite leaf_ctx_filter_check resolve_link resolve_r_chain_pre_false_check.
  exact: r_chain_pre_false_check_zero.
Qed.

Lemma sf_prepared_zero gate Q fresh (A : nom_package)
    (va : ValidPackage (loc A) I_forge A_export A) (ha : shrincs_fxmss_terminal A) :
  Pr' ((A ∘ sf_R_known Q fresh) ∘
    (known_message_coll_filter ∘ sf_prepared gate 4)) true = 0.
Proof.
  pose B := (A ∘ sf_R_known Q fresh)%sep.
  have vb : ValidPackage (loc B) I_known_message A_export B := valid_adv_link va.
  rewrite (@perfect_Pr I_known_message _ _ B vb (sf_false_perfect gate)).
  rewrite /B -!sep_link_assoc.
  exact: sf_false_terminal_zero ha.
Qed.
