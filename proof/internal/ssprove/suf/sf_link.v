(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_link

    The canonical stateful route through the two tree reductions.
    Only the anchored strong leaf experiment remains on the right. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical shape scheme leaf.known_message_game
  leaf.known_message.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.split
  router.stateful router.stateful_sim router.stateful_bound guard.router_stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games sf_router
  sf_route sf_repro sf_alignment sf_collision sf_comparison sf_provenance sf_history
  sf_known sf_tree_bound.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Definition sf_numeric (Q : shrincs_fxmss_resources) : Axioms.R :=
    (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R) +
    (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
      ((2 ^ 128)%nat)%:R.

Theorem sf_strong_leaf_bound hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  let f := same_fresh (shrincs_rom_scheme hedged) in
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let B := (A ∘ shrincs_R_logged_stateful f hedged q_s q_h)%sep in
  Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some false) true) true <=
    sf_numeric Q + (sf_tree_cost Q sf_forwarded B +
      Pr' ((B ∘ sf_R_known Q sf_forwarded) ∘
        (known_message_coll_filter ∘ sf_known sf_strong_gate)) true).
Proof.
  cbv zeta.
  set A := shrincs_forger hedged LA c vc.
  set f := same_fresh (shrincs_rom_scheme hedged).
  pose Q := shrincs_fxmss_resources_of q_s q_h.
  pose B := (A ∘ shrincs_R_logged_stateful f hedged q_s q_h)%sep.
  have va : ValidPackage (loc A) shrincs_prf_interface A_export A := pack_valid A.
  have vb : ValidPackage (loc B) I_forge A_export B := valid_adv_link va.
  have hc := sf_filtered_comparison f hedged q_s q_h A va.
  cbv zeta in hc.
  have hp := sf_byte_provenance shrincs_fxmss_sha256 Q hedged q_s q_h LA c vc.
  cbv zeta in hp.
  rewrite hp in hc.
  eapply le_trans; first exact: hc.
  apply: lerD; first exact: lexx.
  exact: (sf_trees_bound Q sf_forwarded B vb).
Qed.
