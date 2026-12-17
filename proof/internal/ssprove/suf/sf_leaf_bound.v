(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_leaf_bound

    The first two terms exclude a changed signature for the same
    encoded grinding input. Only then change the root distribution.
    After the fourteen UD steps the four ordinary witness types apply,
    with strong input freshness in the grinding game. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games bound.canonical
  leaf.known_message_game leaf.known_message leaf.uniform
  leaf.chain_tcr.reduction leaf.chain_pre.reduction.
From Shrincs.internal.ssprove.suf.grind Require Import instances.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_known sf_input
  sf_early sf_early_hop sf_prepared sf_ud sf_reductions sf_suffix sf_zero sf_grind_hop.
From mathcomp Require Import reals distr realsum.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Definition sf_leaf_cost (A : nom_package) : Axioms.R :=
  let B := (A ∘ known_message_coll_filter)%sep in
  AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (sf_budget false))
    (B ∘ sf_R_early false) +
  (AdvOf (SMTCR_game shrincs_thf wots_c_hash_class (sf_budget true))
     (B ∘ sf_R_early true) +
  ((\sum_(0 <= s < 14)
    AdvOf (SMUD_game shrincs_thf wots_c_hash_class (2 ^ 69))
      ((B ∘ sf_C_roots sf_new_input) ∘ R_leaf_prepared_ud s)) +
  (AdvOf (fxmss_grind_strong_game (2 ^ 64)) (B ∘ sf_R_grind sf_new_input) +
  (AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
     (B ∘ sf_R_compress sf_new_input) +
  (AdvOf (SMTCR_game shrincs_thf wots_c_hash_class r_chain_tcr_budget)
     (B ∘ sf_R_chain_tcr sf_new_input) +
   AdvOf (SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget)
     (B ∘ sf_R_chain_pre sf_new_input)))))).

Lemma sf_leaf_distance (A : adversary I_known_message) :
  Adv (sf_known sf_strong_gate) (sf_prepared sf_new_input 4)
    (A ∘ known_message_coll_filter) <= sf_leaf_cost A.
Proof.
  have le_of_eq (x y : Axioms.R) : x = y -> x <= y by move=> ->.
  have hp := sf_early_advantage false A.
  have hh := sf_early_advantage true A.
  rewrite /sf_leaf_cost.
  eapply le_trans; first exact: (Adv_triangle (G2 := sf_known sf_ends_gate)).
  apply: lerD; first exact (le_of_eq _ _ hp).
  eapply le_trans; first exact: (Adv_triangle (G2 := sf_known sf_pair_gate)).
  apply: lerD; first exact (le_of_eq _ _ hh).
  eapply le_trans; first exact: (Adv_triangle (G2 := sf_prepared sf_new_input 0)).
  apply: lerD; first exact: (sf_ud_bound sf_new_input A).
  eapply le_trans; first exact: (Adv_triangle (G2 := sf_prepared sf_new_input 1)).
  apply: lerD; first by rewrite (sf_grind_advantage A).
  eapply le_trans; first exact: (Adv_triangle (G2 := sf_prepared sf_new_input 2)).
  apply: lerD; first by rewrite (sf_compress_advantage sf_new_input A).
  eapply le_trans; first exact: (Adv_triangle (G2 := sf_prepared sf_new_input 3)).
  by rewrite (sf_chain_tcr_advantage sf_new_input A)
    (sf_chain_pre_advantage sf_new_input A).
Qed.

Lemma sf_leaf_bound Q fresh (A : nom_package)
    (va : ValidPackage (loc A) I_forge A_export A) (ha : shrincs_fxmss_terminal A) :
  let B := (A ∘ sf_R_known Q fresh)%sep in
  Pr' (B ∘ (known_message_coll_filter ∘ sf_known sf_strong_gate)) true <= sf_leaf_cost B.
Proof.
  cbv zeta.
  pose B := (A ∘ sf_R_known Q fresh)%sep.
  have vb : ValidPackage (loc B) I_known_message A_export B := valid_adv_link va.
  pose C := mkpackage (loc B) B vb.
  have ec : as_nom C = B by apply: eq_nom_package; reflexivity.
  have single (G H D : nom_package) :
      Pr' (D ∘ H) true = 0 -> Adv G H D = Pr' (D ∘ G) true.
  { by move=> hz; rewrite AdvE hz subr0 ger0_norm. }
  have hd := sf_leaf_distance C.
  rewrite ec -Adv_reduction in hd.
  have hz : Pr' (B ∘ known_message_coll_filter ∘ sf_prepared sf_new_input 4) true = 0 :=
    sf_prepared_zero sf_new_input Q fresh A va ha.
  rewrite (single _ _ _ hz) in hd.
  exact hd.
Qed.
