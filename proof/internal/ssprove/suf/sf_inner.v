(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_inner

    A common client and simulation rule for the four prepared-leaf
    reductions. Each keeps its EU setup and the standard single-use
    signing oracle. Only CHECK and its simulation need a new test. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra.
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
  sf_input sf_prepared.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Inner.
Context (I : Interface)
  (gen : shrincs_fxmss_structure -> shrincs_fxmss_digest_table ->
    raw_code leaf_opening_public)
  (check : leaf_opening_opening -> raw_code 'bool)
  (vg : forall sp sd, ValidCode prepared_leaf_locs I (gen sp sd))
  (vc : forall q, ValidCode prepared_leaf_locs I (check q))
  (ve : fhas I (mkopsig EVAL leaf_opening_eval_input (bytes 16))).

Definition sf_inner : package I I_known_message.
Proof.
  notypeclasses refine [package prepared_leaf_locs;
    [ known_message_gen ] : { shrincs_fxmss_structure × shrincs_fxmss_digest_table ~>
      leaf_opening_public } '(sp, sd) { gen sp sd };
    [ known_message_sign ] : { 'nat ~> 'option leaf_opening_signature } (j) {
      prepared_leaf_sign j };
    [ known_message_check ] : { leaf_opening_opening ~> 'bool } (q) { check q };
    [ known_message_eval ] : { leaf_opening_eval_input ~> bytes 16 } (q) {
      call [ EVAL ] : { leaf_opening_eval_input ~> bytes 16 } q }
  ].
  repeat eapply valid_package_cons.
  - exact: valid_empty_package.
  - move=> q; eapply valid_opr; first exact ve.
    by move=> x; apply: valid_ret.
  - exact vc.
  - exact: prepared_leaf_sign_valid.
  - by move=> [sp sd]; apply: vg.
Defined.

Lemma sf_inner_genE sp sd :
  resolve sf_inner (known_message_gen, (shrincs_fxmss_structure ×
    shrincs_fxmss_digest_table, leaf_opening_public)) (sp, sd) = gen sp sd.
Proof. by rewrite /sf_inner /resolve /= coerce_kleisliE. Qed.

Lemma sf_inner_signE j :
  resolve sf_inner (known_message_sign, ('nat, 'option leaf_opening_signature)) j =
    prepared_leaf_sign j.
Proof. by rewrite /sf_inner /resolve /= coerce_kleisliE. Qed.

Lemma sf_inner_checkE q :
  resolve sf_inner (known_message_check, (leaf_opening_opening, 'bool)) q = check q.
Proof. by rewrite /sf_inner /resolve /= coerce_kleisliE. Qed.

Lemma sf_inner_evalE q :
  resolve sf_inner (known_message_eval, (leaf_opening_eval_input, bytes 16)) q =
    (call [ EVAL ] : { leaf_opening_eval_input ~> bytes 16 } q).
Proof. by rewrite /sf_inner /resolve /= coerce_kleisliE. Qed.

Local Opaque sf_inner sf_prepared known_message_coll_filter.

Definition sf_sim (inv : precond) {B : choiceType} (c d : raw_code B) :=
  ⊢ ⦃ fun '(h0, h1) => inv (h0, h1) ⦄ c ≈ d
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ inv (h0, h1) ⦄.

Lemma sf_inner_sim gate r (H : raw_package) inv :
  (forall sp sd, sf_sim inv (prepared_leaf_gen sp sd) (code_link (gen sp sd) H)) ->
  (forall j, sf_sim inv (prepared_leaf_sign j) (code_link (prepared_leaf_sign j) H)) ->
  (forall q, sf_sim inv (sf_prepared_check gate r q) (code_link (check q) H)) ->
  (forall arg, let q := known_message_filter_request arg in
    sf_sim inv (pp ← prepared_leaf_seed ;; ret (Th pp q.1 q.2))
      (resolve H (EVAL, (leaf_opening_eval_input, bytes 16)) q)) ->
  eq_up_to_inv I_known_message inv
    (known_message_coll_filter ∘ sf_prepared gate r)%pack
    ((known_message_coll_filter ∘ sf_inner) ∘ H)%pack.
Proof.
  move=> hg hs hc he id S T arg has; fmap_invert has.
  - case: arg => sp sd.
    rewrite !resolve_link resolve_known_message_filter_gen.
    cbn [code_link].
    rewrite !bind_ret sf_prepared_genE sf_inner_genE.
    exact: hg.
  - rewrite !resolve_link resolve_known_message_filter_sign.
    cbn [code_link].
    rewrite !bind_ret sf_prepared_signE.
    exact: hs.
  - rewrite !resolve_link resolve_known_message_filter_check.
    cbn [code_link].
    rewrite !bind_ret sf_prepared_checkE sf_inner_checkE.
    exact: hc.
  - rewrite !resolve_link resolve_known_message_filter_eval
      /known_message_filter_eval !code_link_bind.
    cbn [code_link].
    rewrite sf_prepared_evalE sf_inner_evalE !bind_ret.
    cbn [code_link].
    rewrite bind_ret.
    eapply r_bind with (mid := fun '(x0, h0) '(x1, h1) => x0 = x1 /\ inv (h0, h1)).
    + exact: (he arg).
    + move=> x0 x1; apply r_ret => h0 h1 [-> hi].
      by split.
Qed.

End Inner.
