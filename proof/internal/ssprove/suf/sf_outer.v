(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_outer

    Reduce the remaining anchored event to a strong known-message
    opening. The simulator still restricts evaluation requests in the
    same way as the EU colliding-input filter. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.outer_forge leaf.outer_sign leaf.outer_hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_outer_check sf_outer_forge.
From Shrincs.internal.ssprove.slh Require Import fors.cover_hop.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_known_prefix :=
  [interface
    [ known_message_gen ] :
      { shrincs_fxmss_structure × shrincs_fxmss_digest_table ~> leaf_opening_public };
    [ known_message_sign ] : { 'nat ~> 'option leaf_opening_signature }
  ].

Lemma sf_ctx_gen_prefix setup :
  ValidCode leaf_ctx_locs sf_known_prefix (leaf_ctx_gen setup).
Proof.
  rewrite /leaf_ctx_gen.
  ssprove_valid.
  exact: shrincs_fxmss_sample_digests_valid.
Qed.

Lemma sf_ctx_sign_prefix Q cm :
  ValidCode leaf_ctx_locs sf_known_prefix (leaf_ctx_sign Q cm).
Proof. rewrite /leaf_ctx_sign; ssprove_valid. Qed.

Local Opaque known_message_gen_body known_message_sign_body.

Lemma sf_known_prefixE gate {T : choiceType} (c : raw_code T) :
  ValidCode leaf_ctx_locs sf_known_prefix c ->
  code_link c (known_message_coll_filter ∘ sf_known gate)%pack =
  code_link c (known_message_coll_filter ∘ G_known_message shrincs_fxmss_sha256 true)%pack.
Proof.
  move=> vc.
  apply: code_link_resolve_eq vc _.
  move=> o ho x.
  fmap_invert ho.
  - case: x => sp sd.
    rewrite leaf_outer_resolve_gen resolve_link /known_message_coll_filter
      /resolve /= coerce_kleisliE.
    cbn [code_link].
    by rewrite !bind_ret /sf_known /resolve /= coerce_kleisliE.
  - rewrite leaf_outer_resolve_sign resolve_link /known_message_coll_filter
      /resolve /= coerce_kleisliE.
    cbn [code_link].
    by rewrite !bind_ret /sf_known /resolve /= coerce_kleisliE.
Qed.

Local Opaque leaf_ctx_gen leaf_ctx_sign.

Lemma sf_outer_genE Q arg :
  resolve (R_known_message Q)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) arg = leaf_ctx_gen arg.
Proof. by rewrite /R_known_message /resolve /= coerce_kleisliE. Qed.

Lemma sf_outer_signE Q arg :
  resolve (R_known_message Q)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) arg =
    leaf_ctx_sign Q arg.
Proof. by rewrite /R_known_message /resolve /= coerce_kleisliE. Qed.

Lemma sf_outer_hashE Q arg :
  resolve (R_known_message Q)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) arg =
    leaf_ctx_hash Q arg.
Proof. by rewrite /R_known_message /resolve /= coerce_kleisliE. Qed.

Lemma sf_outer_perfect Q fresh :
  perfect I_forge
    (sf_preassigned shrincs_fxmss_sha256 Q fresh true sf_anchored)
    (sf_R_known Q fresh ∘ known_message_coll_filter ∘ sf_known sf_strong_gate).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ leaf_outer_inv).
  - exact: leaf_outer_inv_invariant.
  - move=> id S T arg has.
    rewrite resolve_link /sf_preassigned /sf_R_known.
    fmap_invert has.
    + rewrite !sf_genE -forge_full_signature_digest_filtered_eq sf_outer_genE
        (sf_known_prefixE _ _ (sf_ctx_gen_prefix arg)).
      exact: leaf_outer_gen_sim.
    + rewrite !sf_signE -forge_full_signature_digest_filtered_eq sf_outer_signE
        (sf_known_prefixE _ _ (sf_ctx_sign_prefix Q arg)).
      exact: leaf_outer_sign_sim.
    + rewrite !sf_hashE -forge_full_signature_digest_filtered_eq sf_outer_hashE
        (code_link_scheme _ _ _ _ (leaf_outer_hash_valid Q arg)).
      have he : resolve (G_forge_full_signature shrincs_fxmss_sha256 Q
          (fun _ _ _ _ _ => true) true)
          (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) arg =
          leaf_ctx_hash Q arg.
      { by rewrite /G_forge_full_signature /leaf_ctx_hash /resolve /= coerce_kleisliE. }
      rewrite -he.
      apply: r_code_stable.
      exact: leaf_outer_hash_stable.
    + case: arg => cm sg.
      rewrite !sf_forgeE.
      exact: sf_outer_forge_sim.
Qed.
