(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_tree

    The EU tree reduction, with arbitrary freshness and a selector
    on the committed table. Only the terminal operation changes. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude toolkit.denotational_rules toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params scheme games tree.forgery tree.classify shape digest.filtered instance
  tree.reduction tree.preservation tree.hop.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_dispatch.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_R_tree P Q fresh keep select :=
  sf_service _ (R_tree P Q)
    (sf_dispatch P fresh keep select (shrincs_fxmss_tree_route P))
    (fun cm sg => sf_dispatch_valid P fresh keep select _ _ cm sg
      (shrincs_fxmss_tree_route_valid P shrincs_fxmss_locs)).

Local Opaque shrincs_fxmss_tree_inv shrincs_fxmss_tree_rel smtcr.SMTCR_game.

Lemma sf_tree_forge P Q fresh keep select bit cm sg :
  ⊢ ⦃ λ '(h0,h1), shrincs_fxmss_tree_inv P (h0,h1) ⦄
    sf_local_check P fresh true
      (sf_after keep select (keep_no_tree_collision P) bit) cm sg ≈
    code_link (sf_dispatch P fresh keep select (shrincs_fxmss_tree_route P) cm sg)
      (smtcr.SMTCR_game (shrincs_fxmss_hash_function P) fxmss_tree_class
        (shrincs_fxmss_leaf_capacity Q - 1) bit)
  ⦃ λ '(x,h0) '(y,h1), x = y /\ shrincs_fxmss_tree_inv P (h0,h1) ⦄.
Proof.
  eapply r_pr_code_rhs.
  - move=> h0 h1 hi.
    apply: (sf_dispatch_known _ _ _ _ _ _ _ _ (shrincs_fxmss_tree_ready P)).
    + move=> st kt h mp.
      apply: shrincs_fxmss_tree_ready_put. by [].
    + move=> st hs.
      apply: shrincs_fxmss_tree_ready_put; first by [].
      exact: shrincs_fxmss_tree_inv_ready hi hs.
    + move=> st kt a md fsig h hr hv.
      have he := shrincs_fxmss_tree_route_known P Q bit st kt a md fsig h
        'bool (fun b => ret b) hr hv.
      rewrite bind_ret in he.
      exact he.
  - apply: r_code_stable.
    apply: sf_check_stable.
    + move=> l hl.
      apply: shrincs_fxmss_tree_inv_get.
      rewrite /shrincs_fxmss_tree_service_locs.
      fmap_invert hl; fmap_solve.
    + apply: shrincs_fxmss_tree_inv_put. by [].
    + exact: shrincs_fxmss_tree_lookup_stable.
Qed.

Lemma sf_tree_perfect P Q fresh keep select bit :
  perfect I_forge
    (sf_preassigned P Q fresh true
      (sf_after keep select (keep_no_tree_collision P) bit))
    (sf_R_tree P Q fresh keep select ∘
      smtcr.SMTCR_game (shrincs_fxmss_hash_function P) fxmss_tree_class
        (shrincs_fxmss_leaf_capacity Q - 1) bit).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ (shrincs_fxmss_tree_inv P)).
  - cbv beta delta [shrincs_fxmss_tree_inv].
    ssprove_invariant.
    cbv beta delta [shrincs_fxmss_tree_rel].
    by [].
  - move=> id S T arg has.
    rewrite resolve_link /sf_preassigned /sf_R_tree.
    fmap_invert has.
    + rewrite !sf_genE -forge_full_signature_digest_filtered_eq.
      exact: shrincs_fxmss_tree_gen_sim.
    + rewrite !sf_signE -forge_full_signature_digest_filtered_eq.
      exact: shrincs_fxmss_tree_sign_sim.
    + rewrite !sf_hashE -forge_full_signature_digest_filtered_eq.
      exact: shrincs_fxmss_tree_hash_sim.
    + case: arg => cm sg.
      rewrite !sf_forgeE.
      exact: sf_tree_forge.
Qed.

Lemma sf_tree_advantage Q fresh keep select (A : adversary I_forge) :
  Adv (sf_preassigned shrincs_fxmss_sha256 Q fresh true keep)
    (sf_preassigned shrincs_fxmss_sha256 Q fresh true
      (sf_after keep select (keep_no_tree_collision shrincs_fxmss_sha256) false)) A =
  AdvOf (fxmss_tree_game (shrincs_fxmss_leaf_capacity Q - 1))
    (A ∘ sf_R_tree shrincs_fxmss_sha256 Q fresh keep select).
Proof.
  have he b : smtcr.SMTCR_game (shrincs_fxmss_hash_function shrincs_fxmss_sha256)
    fxmss_tree_class
      (shrincs_fxmss_leaf_capacity Q - 1) b = fxmss_tree_game (shrincs_fxmss_leaf_capacity
        Q - 1) b.
    apply: package_ext => x.
    reflexivity.
    cbv delta [smtcr.SMTCR_game].
    reflexivity.
  have hr : perfect I_forge (sf_preassigned shrincs_fxmss_sha256 Q fresh true keep)
    (sf_R_tree shrincs_fxmss_sha256 Q fresh keep select ∘
      smtcr.SMTCR_game (shrincs_fxmss_hash_function shrincs_fxmss_sha256)
        fxmss_tree_class (shrincs_fxmss_leaf_capacity Q - 1) true)
    := sf_tree_perfect shrincs_fxmss_sha256 Q fresh keep select true.
  rewrite (Adv_perfect_l hr)
    (Adv_perfect_r (sf_tree_perfect shrincs_fxmss_sha256 Q fresh keep select false))
    !he.
  exact: Adv_reduction.
Qed.
