(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_comparison

    Endpoint comparison with the EU numeric charges. Unlike the EU
    terminal game this endpoint allows a previously signed message. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical shape scheme.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.split
  router.stateful router.stateful_sim router.stateful_bound guard.router_stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games sf_router
  sf_route sf_repro sf_alignment sf_collision.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma sf_digest_comparison Q fresh (A : nom_package)
    (VA : ValidPackage (loc A) I_forge A_export A) :
  Pr' (A ∘ sf_randomized shrincs_fxmss_sha256 Q fresh) true <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    Pr' (A ∘ sf_preassigned shrincs_fxmss_sha256 Q fresh true sf_all) true.
Proof.
  pose B := mkpackage (loc A) A VA.
  have eB : as_nom B = A by apply: eq_nom_package; reflexivity.
  have hr := sf_repro_bound Q fresh B.
  have ha := sf_digest_alignment shrincs_fxmss_sha256 Q
    (byte_tuple_lossless 32) fresh B.
  have hd := sf_digest_filter_sha256_bound Q fresh B.
  rewrite eB in hr ha hd.
  rewrite -lerBlDr.
  eapply le_trans; first exact: ler_norm.
  rewrite -AdvE addrC.
  eapply le_trans; first exact: (Adv_triangle
    (G2 := sf_reprogrammed shrincs_fxmss_sha256 Q fresh)).
  apply: lerD; first exact: hr.
  eapply le_trans; first exact: (Adv_triangle
    (G2 := sf_preassigned shrincs_fxmss_sha256 Q fresh false sf_all)).
  by rewrite ha add0r.
Qed.

Lemma sf_filtered_comparison accept hedged q_s q_h (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let B := (A ∘ shrincs_R_logged_stateful accept hedged q_s q_h)%sep in
  Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h (Some false) true) true <=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R +
    Pr' (B ∘ sf_preassigned shrincs_fxmss_sha256 Q sf_forwarded true sf_all) true.
Proof.
  cbv zeta.
  rewrite (sf_route_probability _ _ _ _ A VA).
  pose B := (A ∘ shrincs_R_logged_stateful accept hedged q_s q_h)%sep.
  have vB : ValidPackage (loc B) I_forge A_export B := valid_adv_link VA.
  exact: (sf_digest_comparison _ _ B vB).
Qed.
