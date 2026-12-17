(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_bound

    SAME on the stateful route. Use the actual signed bytes to exclude
    a replay. Bind the path and the WOTS opening before changing roots,
    then require a fresh encoded grinding input in the prepared game. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bound.canonical leaf.known_message_game leaf.known_message leaf.uniform
  leaf.chain_tcr.reduction leaf.chain_pre.reduction.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment security theorem.
From Shrincs.internal.ssprove.suf.grind Require Import instances.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games sf_router
  sf_history sf_known sf_tree sf_paired sf_tree_bound sf_link sf_input sf_early
  sf_prepared sf_reductions sf_leaf_bound.
From mathcomp Require Import reals distr realsum.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma sf_budget_pk : sf_budget false = (2 ^ 64)%nat.
Proof.
  have ew : sf_width false = 1%nat by reflexivity.
  rewrite /sf_budget ew.
  exact: muln1.
Qed.

Lemma sf_budget_hash : sf_budget true = (2 ^ 64 * (32 * 16))%nat.
Proof.
  have ew : sf_width true = (32 * 16)%nat by reflexivity.
  exact (f_equal (muln (2 ^ 64)) ew).
Qed.

Lemma sf_aggregate hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  let f := same_fresh (shrincs_rom_scheme hedged) in
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let B := (A ∘ shrincs_R_logged_stateful f hedged q_s q_h)%sep in
  Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some false) true) true <=
    sf_numeric Q + (sf_tree_cost Q sf_forwarded B +
      sf_leaf_cost (B ∘ sf_R_known Q sf_forwarded)).
Proof.
  cbv zeta.
  set A := shrincs_forger hedged LA c vc.
  set f := same_fresh (shrincs_rom_scheme hedged).
  pose B := (A ∘ shrincs_R_logged_stateful f hedged q_s q_h)%sep.
  have va : ValidPackage (loc A) shrincs_prf_interface A_export A := pack_valid A.
  have vb : ValidPackage (loc B) I_forge A_export B := valid_adv_link va.
  have ht : shrincs_fxmss_terminal B :=
    sf_router_terminal f hedged q_s q_h A (shrincs_forger_terminal hedged LA c vc).
  eapply le_trans; first exact: (sf_strong_leaf_bound hedged q_s q_h LA c vc).
  apply: lerD; first exact: lexx.
  apply: lerD; first exact: lexx.
  exact: (sf_leaf_bound (shrincs_fxmss_resources_of q_s q_h) sf_forwarded B vb ht).
Qed.

(** Reassociate the two numeric terms, three tree terms and seven
    leaf terms without reordering the sequence of reductions. *)
Lemma sf_regroup (V : zmodType) (r d t u x p h steps g c tcr pre : V) :
  r + d + t + u + x + p + h + steps + g + c + tcr + pre =
  r + d + (t + u + x + (p + (h + (steps + (g + (c + (tcr + pre))))))).
Proof. by rewrite -!addrA. Qed.

(** The router [R] records full signatures. [D] additionally places the
    known-message game behind the same evaluation filter as in EU. *)
Theorem shrincs_same_stateful_bound hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  let f := same_fresh (shrincs_rom_scheme hedged) in
  let Q := shrincs_fxmss_resources_of q_s q_h in
  let P := shrincs_fxmss_sha256 in
  let R := shrincs_R_logged_stateful f hedged q_s q_h in
  let D := fun C : nom_package =>
    (R ∘ sf_R_known Q sf_forwarded ∘ known_message_coll_filter ∘ C)%sep in
  Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some false) true) true <=
    ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
  + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
  + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
       (A ∘ R ∘ sf_R_tree P Q sf_forwarded (sf_distinct P) (sf_selected false))
  + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
       (A ∘ R ∘ sf_R_tree P Q sf_forwarded sf_tree_first (sf_selected true))
  + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
       (A ∘ R ∘ sf_R_paired P Q sf_forwarded sf_tree_second sf_all)
  + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
       (A ∘ D (sf_R_early false))
  + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class (2 ^ 64 * (32 * 16)))
       (A ∘ D (sf_R_early true))
  + (\sum_(0 <= s < 14)
       AdvOf (SMUD_game shrincs_thf wots_c_hash_class (2 ^ 69))
         (A ∘ D (sf_C_roots sf_new_input ∘ R_leaf_prepared_ud s)))
  + AdvOf (fxmss_grind_strong_game (2 ^ 64)) (A ∘ D (sf_R_grind sf_new_input))
  + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
       (A ∘ D (sf_R_compress sf_new_input))
  + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class (2 ^ 64 * (32 * 16)))
       (A ∘ D (sf_R_chain_tcr sf_new_input))
  + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class (2 ^ 64 * 32))
       (A ∘ D (sf_R_chain_pre sf_new_input)).
Proof.
  cbv zeta.
  rewrite sf_regroup.
  eapply le_trans; first exact: (sf_aggregate hedged q_s q_h LA c vc).
  cbv beta iota delta [sf_numeric shrincs_fxmss_leaf_capacity
    shrincs_fxmss_hash_budget shrincs_fxmss_sign_budget shrincs_fxmss_resources_of].
  have link (G H U V W : nom_package) :
      Adv G H (U ∘ V ∘ W) = Adv G H ((U ∘ V) ∘ W).
  { by rewrite sep_link_assoc. }
  have lift (x y : Axioms.R) : y = x -> x <= y by move=> ->.
  have tree (G H U V W : nom_package) :
      Adv G H ((U ∘ V) ∘ W) <= Adv G H (U ∘ V ∘ W).
  { exact (lift _ _ (link G H U V W)). }
  have leaf (G H U V W X Y : nom_package) :
      Adv G H ((((U ∘ V) ∘ W) ∘ X) ∘ Y) <= Adv G H (U ∘ V ∘ W ∘ X ∘ Y).
  { exact (lift _ _ (eq_trans (link G H U V (W ∘ X ∘ Y))
      (eq_trans (link G H (U ∘ V) W (X ∘ Y)) (link G H ((U ∘ V) ∘ W) X Y)))). }
  have ud (G H U V W X Y Z : nom_package) :
      Adv G H (((((U ∘ V) ∘ W) ∘ X) ∘ Y) ∘ Z) <=
      Adv G H (U ∘ V ∘ W ∘ X ∘ Y ∘ Z).
  { rewrite (link G H U V (W ∘ X ∘ Y ∘ Z)).
    exact (leaf G H (U ∘ V) W X Y Z). }
  apply: lerD; first exact: lexx.
  apply: lerD.
  - rewrite /sf_tree_cost /shrincs_fxmss_leaf_capacity shrincs_sf_paired_budget.
    apply: lerD; last exact: tree.
    apply: lerD; exact: tree.
  - rewrite /sf_leaf_cost /r_chain_tcr_budget /r_chain_pre_budget
      sf_budget_pk sf_budget_hash.
    apply: lerD; first exact: leaf.
    apply: lerD; first exact: leaf.
    apply: lerD.
    + apply: ler_sum_nat => s _.
      exact: ud.
    + apply: lerD; first exact: leaf.
      apply: lerD; first exact: leaf.
      apply: lerD; exact: leaf.
Qed.
