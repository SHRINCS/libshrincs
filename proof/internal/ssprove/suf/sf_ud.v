(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_ud

    Lift both endpoint couplings over the opening test. Between them
    the existing fourteen root hybrids apply without modification. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.initial_coupling leaf.prepared_coupling
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_ud_check.
From Shrincs.internal.ssprove.fxmss Require Import bound.leaf.
From mathcomp Require Import reals.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque sf_known sf_prepared sf_C_roots G_leaf_roots known_message_coll_filter
  known_message_coupling_inv prepared_leaf_coupling_inv leaf_ctx_ud_gen
  leaf_ctx_ud_sign sf_ud_check known_message_gen_body known_message_sign_body
  sf_known_check prepared_leaf_gen prepared_leaf_sign sf_prepared_check.

Lemma sf_initial_perfect gate :
  perfect I_known_message (known_message_coll_filter ∘ sf_known (sf_leaf_input gate))
    (known_message_coll_filter ∘ sf_C_roots gate ∘ G_leaf_roots 0).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ known_message_coupling_inv).
  - exact: (known_message_coupling_inv_invariant true).
  - intros id S T arg has; fmap_invert has.
    + (* GEN agrees with the initial leaf-root coupling. *)
      case: arg => sp sd.
      rewrite !resolve_link resolve_known_message_filter_gen.
      cbn [code_link].
      rewrite !bind_ret sf_initial_genE resolve_link sf_ud_genE.
      exact: known_message_coupling_gen_sim.
    + (* SIGN returns the same cached signature. *)
      rewrite !resolve_link resolve_known_message_filter_sign.
      cbn [code_link].
      rewrite !bind_ret sf_initial_signE resolve_link sf_ud_signE.
      have hv := leaf_ctx_ud_sign_valid emptym arg.
      rewrite (code_link_scheme _ _ _ _ hv).
      exact: known_message_coupling_sign_sim.
    + rewrite !resolve_link resolve_known_message_filter_check.
      cbn [code_link].
      rewrite !bind_ret sf_known_checkE resolve_link sf_ud_checkE.
      have hv := sf_ud_check_valid gate emptym arg.
      rewrite (code_link_scheme _ _ _ _ hv).
      exact: sf_initial_check.
    + have hg : resolve (sf_known (sf_leaf_input gate))
        (known_message_eval, (leaf_opening_eval_input, bytes 16))
          (known_message_filter_request arg) =
        (pp ← leaf_opening_seed shrincs_fxmss_sha256 ;;
         ret (Th pp (known_message_filter_request arg).1 (known_message_filter_request
           arg).2)).
      { by rewrite sf_initial_evalE /shrincs_fxmss_hash_eval. }
      rewrite !resolve_link resolve_known_message_filter_eval
        /known_message_filter_eval !code_link_bind.
      cbn [code_link].
      rewrite hg resolve_link sf_ud_evalE !bind_ret.
      cbn [code_link].
      rewrite bind_ret.
      eapply r_bind with
        (mid := fun '(x0,h0) '(x1,h1) => x0 = x1 /\ known_message_coupling_inv (h0,h1)).
      * apply: known_message_coupling_eval_sim.
        by have /and3P[hout _] := known_message_filter_request_outside arg.
      * move=> x0 x1.
        apply r_ret => h0 h1 [-> hi].
        by split.
Qed.

Lemma sf_final_perfect gate :
  perfect I_known_message (known_message_coll_filter ∘ sf_prepared gate 0)
    (known_message_coll_filter ∘ sf_C_roots gate ∘ G_leaf_roots 14).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ prepared_leaf_coupling_inv).
  - exact: (prepared_leaf_coupling_inv_invariant true).
  - intros id S T arg has; fmap_invert has.
    + (* GEN agrees with the prepared-leaf root coupling. *)
      case: arg => sp sd.
      rewrite !resolve_link resolve_known_message_filter_gen.
      cbn [code_link].
      rewrite !bind_ret sf_prepared_genE resolve_link sf_ud_genE.
      exact: prepared_leaf_coupling_gen_sim.
    + (* SIGN returns the same cached signature. *)
      rewrite !resolve_link resolve_known_message_filter_sign.
      cbn [code_link].
      rewrite !bind_ret sf_prepared_signE resolve_link sf_ud_signE.
      have hv := leaf_ctx_ud_sign_valid emptym arg.
      rewrite (code_link_scheme _ _ _ _ hv).
      exact: prepared_leaf_coupling_sign_sim.
    + rewrite !resolve_link resolve_known_message_filter_check.
      cbn [code_link].
      rewrite !bind_ret sf_prepared_checkE resolve_link sf_ud_checkE.
      have hv := sf_ud_check_valid gate emptym arg.
      rewrite (code_link_scheme _ _ _ _ hv).
      exact: sf_final_check.
    + rewrite !resolve_link resolve_known_message_filter_eval
        /known_message_filter_eval !code_link_bind.
      cbn [code_link].
      rewrite sf_prepared_evalE resolve_link sf_ud_evalE !bind_ret.
      cbn [code_link].
      rewrite bind_ret.
      eapply r_bind with
        (mid := fun '(x0,h0) '(x1,h1) => x0 = x1 /\ prepared_leaf_coupling_inv (h0,h1)).
      * apply: prepared_leaf_coupling_eval_sim.
        by have /and3P[hout _] := known_message_filter_request_outside arg.
      * move=> x0 x1.
        apply r_ret => h0 h1 [-> hi].
        by split.
Qed.

Import Order.POrderTheory Num.Theory GRing.Theory.

Lemma sf_ud_bound gate (A : adversary I_known_message) :
  (Adv (sf_known (sf_leaf_input gate)) (sf_prepared gate 0)
     (A ∘ known_message_coll_filter) <=
    \sum_(0 <= s < 14)
      AdvOf (SMUD_game shrincs_thf wots_c_hash_class (2 ^ 69))
        (((A ∘ known_message_coll_filter) ∘ sf_C_roots gate) ∘
          R_leaf_prepared_ud s))%R.
Proof.
  rewrite -Adv_reduction (Adv_perfect_l (sf_initial_perfect gate))
    (Adv_perfect_r (sf_final_perfect gate)) !Adv_reduction.
  pose B := ((A ∘ known_message_coll_filter) ∘ sf_C_roots gate)%sep.
  have va : ValidPackage (loc (A : nom_package)) I_known_message A_export A :=
    pack_valid A.
  have vb : ValidPackage (loc B) I_leaf_prepared_ud A_export B :=
    valid_adv_link (valid_adv_link va).
  exact: (leaf_ud_telescope_valid B vb).
Qed.
