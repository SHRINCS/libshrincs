(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_route

    Lift the EU route reduction to a transcript predicate. The client
    enforces freshness before forwarding the candidate, so the FXMSS
    checker accepts repeated messages. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical shape scheme.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.split
  router.stateful router.stateful_sim router.stateful_bound guard.router_stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games
  sf_router sf_terminal.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma sf_route_perfect accept hedged q_s q_h :
  perfect shrincs_prf_interface
    (shrincs_logged_post_prf accept hedged q_s q_h (Some false) true)
    (shrincs_R_logged_stateful accept hedged q_s q_h ∘
      sf_randomized shrincs_fxmss_sha256
        (shrincs_fxmss_resources_of q_s q_h) sf_forwarded).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ shrincs_stateful_sim_inv).
  - change (Invariant (shrincs_logged_locations shrincs_prf_locations)
      (unionm (shrincs_logged_locations shrincs_stateful_locations) shrincs_fxmss_locs)
      shrincs_stateful_sim_inv).
    apply: (shrincs_logged_invariant _ _ _ _ _ shrincs_stateful_sim_invariant).
    + exact: shrincs_logged_outside.
    + exact: shrincs_logged_outside_link.
  - move=> id S T arg has.
    rewrite /shrincs_logged_post_prf resolve_link.
    fmap_invert has.
    + rewrite shrincs_logged_genE /shrincs_post_prf_game shrincs_prf_resolve_gen
        sf_router_genE /sf_randomized
        (sf_service_prefix _ _ _ _ _ _ _ (sf_gen_prefix arg)).
      apply: (shrincs_stateful_extend _ false).
      * exact: shrincs_stateful_gen_couple.
      * move=> h hd.
        rewrite /shrincs_prf_gen_body.
        case: (shrincs_setup_valid arg); last reflexivity.
        rewrite Pr_code_get.
        case: (get_heap h shrincs_prf_st_loc) => [st|]; first reflexivity.
        cbn [isSome negb assertD].
        by rewrite Pr_code_get hd.
      * exact: shrincs_stateful_gen_after_forge.
    + rewrite shrincs_logged_signE /shrincs_post_prf_game shrincs_prf_resolve_sign
        sf_router_signE.
      exact: sf_router_sign_couple.
    + rewrite shrincs_logged_hashE /shrincs_post_prf_game shrincs_prf_resolve_hash
        sf_router_hashE /sf_randomized
        (sf_service_prefix _ _ _ _ _ _ _ (sf_hash_prefix q_h arg)).
      apply: (shrincs_stateful_extend _ false).
      * exact: shrincs_stateful_hash_couple.
      * move=> h hd.
        by rewrite /path_rom.hash_body Pr_code_get hd.
      * exact: shrincs_stateful_hash_after_forge.
    + rewrite shrincs_logged_forgeE sf_router_forgeE.
      apply: (shrincs_stateful_extend _ true).
      * exact: sf_router_forge_couple.
      * move=> h hd.
        rewrite /shrincs_logged_forge /shrincs_logged_check Pr_code_get.
        case: (get_heap h shrincs_prf_st_loc) => [st|].
        -- by rewrite Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
        -- by rewrite /= Pr_code_sample dlet_null_ext Pr_code_fail.
      * move=> h hd.
        rewrite /sf_router_forge /terminal_measure /sf_candidate.
        cbn [code_link bind].
        rewrite Pr_code_get.
        case: (get_heap h shrincs_stateful_st_loc) => [st|] /=;
          last by rewrite Pr_code_sample dlet_null_ext Pr_code_fail.
        by rewrite Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

Lemma sf_route_probability accept hedged q_s q_h (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h (Some false) true) true =
  Pr' ((A ∘ shrincs_R_logged_stateful accept hedged q_s q_h) ∘
    sf_randomized shrincs_fxmss_sha256
      (shrincs_fxmss_resources_of q_s q_h) sf_forwarded) true.
Proof.
  rewrite (@perfect_Pr shrincs_prf_interface _ _ A VA
    (sf_route_perfect accept hedged q_s q_h)).
  by rewrite sep_link_assoc.
Qed.
