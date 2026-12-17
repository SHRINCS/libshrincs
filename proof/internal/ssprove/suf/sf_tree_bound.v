(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_tree_bound

    Split the tree extraction by whether the candidate opens the
    digest committed at this coordinate. The extra binding reduction
    covers that case. The paired-tweak charge is common to both cases. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.outer_forge leaf.outer_sign leaf.outer_hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_dispatch sf_tree sf_paired sf_outer_check sf_outer.
From mathcomp Require Import reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Import Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope ring_scope.

Definition sf_selected (same : bool) : sf_filter :=
  fun _ _ sd a md _ => (getm sd a == Some md) == same.

Section Trees.
Let P := shrincs_fxmss_sha256.
Let initial := sf_distinct P.
Definition sf_tree_first :=
  sf_after initial (sf_selected false) (keep_no_tree_collision P) false.
Definition sf_tree_second :=
  sf_after sf_tree_first (sf_selected true) (keep_no_tree_collision P) false.

Lemma sf_tree_end :
  sf_after sf_tree_second sf_all (keep_no_paired_collision P) false = sf_anchored.
Proof.
  do 6 (apply: functional_extensionality; intro).
  rewrite /sf_tree_second /sf_tree_first /sf_after /sf_anchored /sf_all
    /sf_selected /keep_paired_free.
  rewrite /initial /P eqbF_neg eqb_id.
  case: (getm _ _ == Some _); rewrite ?andbT -andbA.
  all: exact: andbC.
Qed.

Definition sf_tree_cost Q fresh (A : nom_package) : Axioms.R :=
  AdvOf (fxmss_tree_game (shrincs_fxmss_leaf_capacity Q - 1))
    (A ∘ sf_R_tree P Q fresh initial (sf_selected false)) +
  AdvOf (fxmss_tree_game (shrincs_fxmss_leaf_capacity Q - 1))
    (A ∘ sf_R_tree P Q fresh sf_tree_first (sf_selected true)) +
  AdvOf (fxmss_tcrx_game (2 * shrincs_fxmss_leaf_capacity Q - 1))
    (A ∘ sf_R_paired P Q fresh sf_tree_second sf_all).

Lemma sf_tree_distance Q fresh (A : adversary I_forge) :
  Adv (sf_preassigned P Q fresh true initial)
    (sf_preassigned P Q fresh true sf_anchored) A <= sf_tree_cost Q fresh A.
Proof.
  rewrite /sf_tree_cost -(sf_tree_advantage Q fresh initial (sf_selected false) A)
    -(sf_tree_advantage Q fresh sf_tree_first (sf_selected true) A)
    -(sf_paired_advantage Q fresh sf_tree_second sf_all A) sf_tree_end.
  eapply le_trans; first exact: (Adv_triangle
    (G2 := sf_preassigned P Q fresh true sf_tree_second)).
  apply: lerD; last exact: lexx.
  exact: (Adv_triangle (G2 := sf_preassigned P Q fresh true sf_tree_first)).
Qed.

Lemma sf_trees_bound Q fresh (A : nom_package)
    (VA : ValidPackage (loc A) I_forge A_export A) :
  Pr' (A ∘ sf_preassigned P Q fresh true initial) true <=
    sf_tree_cost Q fresh A +
    Pr' ((A ∘ sf_R_known Q fresh) ∘
      (known_message_coll_filter ∘ sf_known sf_strong_gate)) true.
Proof.
  pose B := mkpackage (loc A) A VA.
  have eB : as_nom B = A by apply: eq_nom_package; reflexivity.
  have hd := sf_tree_distance Q fresh B.
  rewrite eB in hd.
  rewrite -sep_link_assoc -(@perfect_Pr I_forge _ _ A VA (sf_outer_perfect Q fresh)).
  rewrite -lerBlDr.
  eapply le_trans; first exact: ler_norm.
  rewrite -AdvE.
  exact hd.
Qed.

End Trees.
