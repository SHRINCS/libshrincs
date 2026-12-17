(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_early_hop

    Charge the two binding losses before the UD ladder. Only
    evaluations outside the challenged tweak class are forwarded.
    The client is arbitrary behind the known-message filter. *)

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
  leaf.fixed_batch leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_seed sf_chain sf_input sf_early sf_targets sf_early_sample sf_early_state
  sf_early_gen sf_early_check.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments sf_early_gen : simpl never.
#[local] Arguments sf_early_check : simpl never.
#[local] Arguments sf_seed_gen : simpl never.
#[local] Arguments sf_known_check : simpl never.
#[local] Arguments known_message_sign_body : simpl never.

Lemma sf_seed_genE gate sp sd :
  resolve (sf_seed_game gate) (known_message_gen, (shrincs_fxmss_structure ×
    shrincs_fxmss_digest_table,
    leaf_opening_public)) (sp, sd) =
  sf_seed_gen sp sd.
Proof. by rewrite /sf_seed_game /resolve /= coerce_kleisliE. Qed.

Lemma sf_early_genE hash sp sd :
  resolve (sf_R_early hash) (known_message_gen, (shrincs_fxmss_structure ×
    shrincs_fxmss_digest_table,
    leaf_opening_public)) (sp, sd) =
  sf_early_gen hash sp sd.
Proof. by rewrite /sf_R_early /resolve /= coerce_kleisliE. Qed.

Lemma sf_seed_signE gate j :
  resolve (sf_seed_game gate) (known_message_sign, ('nat, 'option
    leaf_opening_signature)) j = known_message_sign_body j.
Proof. by rewrite /sf_seed_game /resolve /= coerce_kleisliE. Qed.

Lemma sf_seed_evalE gate q :
  resolve (sf_seed_game gate)
    (known_message_eval, (leaf_opening_eval_input, bytes 16)) q =
    (pp ← prepared_leaf_seed ;; ret (Th pp q.1 q.2)).
Proof. by rewrite /sf_seed_game /resolve /= coerce_kleisliE. Qed.

Lemma sf_early_evalE hash q :
  resolve (sf_R_early hash)
    (known_message_eval, (leaf_opening_eval_input, bytes 16)) q =
    (call [ EVAL ] : { leaf_opening_eval_input ~> bytes 16 } q).
Proof. by rewrite /sf_R_early /resolve /= coerce_kleisliE. Qed.

Lemma sf_seed_checkE gate q :
  resolve (sf_seed_game gate) (known_message_check, (leaf_opening_opening, 'bool)) q =
    sf_known_check gate q.
Proof. by rewrite /sf_seed_game /resolve /= coerce_kleisliE. Qed.

Lemma sf_early_checkE hash q :
  resolve (sf_R_early hash) (known_message_check, (leaf_opening_opening, 'bool)) q =
    sf_early_check hash q.
Proof. by rewrite /sf_R_early /resolve /= coerce_kleisliE. Qed.

Lemma sf_early_sign_sim hash b j :
  ⊢ ⦃ fun '(h0, h1) => sf_early_inv hash (h0, h1) ⦄
    known_message_sign_body j ≈ code_link (known_message_sign_body j)
      (SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash) b)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_early_inv hash (h0, h1) ⦄.
Proof.
  rewrite (code_link_scheme _ _ _ _ (sf_seed_sign_valid emptym j)).
  rewrite /known_message_sign_body.
  ssprove_sync.
  { move=> h0 h1 /sf_early_invE [hi _].
    exact: hi leaf_opening_st_loc (ltac:(rewrite /r_compress_private; fmap_solve)). }
  move=> sto.
  ssprove_sync => hs.
  ssprove_sync => hj.
  ssprove_sync.
  { move=> h0 h1 /sf_early_invE [hi _].
    exact: hi leaf_opening_slog_loc (ltac:(rewrite /r_compress_private; fmap_solve)). }
  move=> slog.
  ssprove_sync => hf.
  ssprove_sync.
  { rewrite /sf_early_inv.
    ssprove_invariant. }
  ssprove_sync.
  { move=> h0 h1 /sf_early_invE [hi _].
    exact: hi known_message_cache_loc (ltac:(rewrite /r_compress_private; fmap_solve)). }
  move=> cache; apply r_ret => h0 h1 hi.
  by split.
Qed.

Local Opaque sf_seed_game sf_R_early SMTCR_game known_message_coll_filter sf_early_inv.

Lemma sf_early_perfect hash b :
  perfect I_known_message
    (known_message_coll_filter ∘ sf_seed_game (sf_early_gate hash b))
    ((known_message_coll_filter ∘ sf_R_early hash) ∘
      SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash) b).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ (sf_early_inv hash)).
  - exact: sf_early_inv_invariant.
  - move=> id S T arg has; fmap_invert has.
    + case: arg => sp sd.
      rewrite !resolve_link resolve_known_message_filter_gen.
      cbn [code_link].
      rewrite !bind_ret sf_seed_genE sf_early_genE.
      exact: sf_early_gen_sim.
    + rewrite !resolve_link resolve_known_message_filter_sign.
      cbn [code_link].
      rewrite !bind_ret sf_seed_signE.
      exact: sf_early_sign_sim.
    + rewrite !resolve_link resolve_known_message_filter_check.
      cbn [code_link].
      rewrite !bind_ret sf_seed_checkE sf_early_checkE.
      exact: sf_early_check_sim.
    + rewrite !resolve_link resolve_known_message_filter_eval
        /known_message_filter_eval !code_link_bind.
      cbn [code_link].
      rewrite sf_seed_evalE sf_early_evalE !bind_ret.
      cbn [code_link].
      rewrite bind_ret.
      eapply r_bind with (mid := fun '(x0, h0) '(x1, h1) =>
        x0 = x1 /\ sf_early_inv hash (h0, h1)).
      * apply: sf_early_eval_sim.
        have /and3P[hh hp _] := known_message_filter_request_outside arg.
        by case: hash.
      * move=> x0 x1; apply r_ret => h0 h1 [-> hi].
        by split.
Qed.

Lemma sf_early_advantage hash (A : adversary I_known_message) :
  Adv (sf_known (sf_early_gate hash true)) (sf_known (sf_early_gate hash false))
    (A ∘ known_message_coll_filter) =
  AdvOf (SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash))
    ((A ∘ known_message_coll_filter) ∘ sf_R_early hash).
Proof.
  rewrite (Adv_perfect_l (sf_seed_perfect _)) (Adv_perfect_r (sf_seed_perfect _)).
  rewrite -Adv_reduction.
  rewrite (Adv_perfect_l (sf_early_perfect hash true))
    (Adv_perfect_r (sf_early_perfect hash false)).
  by rewrite Adv_reduction sep_link_assoc.
Qed.
