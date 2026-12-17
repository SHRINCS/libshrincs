(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.bound

    Stateless term of the SAME reduction. All costs use the ordinary
    public target classes and caps. The final two closed reductions are
    the FORS OpenPRE selector followed by DSPR and open TCR. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import bridge.model.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  router.split router.stateless router.stateless_oracles router.stateless_sign_sim
  router.stateless_forge router.stateless_forge_sim guard.path_rom.
From Shrincs.internal.ssprove.slh Require Import games bridge.table
  fors.forger_form fors.cover fors.cover_ideal fors.cover_hop fors.real_split
  sampling.filter.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

From Shrincs.internal.ssprove.lib Require Import games.open_pre.
From Shrincs.internal.ssprove.slh Require Import fors.sim.
From Shrincs.internal.ssprove.suf.sl Require Import router route canonical
  history candidate separation charge wots ladder opening.
From extructures Require Import fperm.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.


Import Order.POrderTheory.
#[local] Open Scope ring_scope.

Lemma shrincs_sl_cost_alpha hedged q_s (A B : nom_package) extra :
  A ≡ B ->
  slh_stateless_cost hedged q_s A extra = slh_stateless_cost hedged q_s B extra.
Proof.
  move=> he.
  have hr (G0 G1 : nom_package) (P : nom_package) :
      Adv G0 G1 (A ∘ P) = Adv G0 G1 (B ∘ P) by rewrite he.
  have hr2 (G0 G1 : nom_package) (P Q : nom_package) :
      Adv G0 G1 ((A ∘ P) ∘ Q) = Adv G0 G1 ((B ∘ P) ∘ Q) by rewrite he.
  have ht a hop hok K :
      slh_charge a hop hok hedged q_s K A = slh_charge a hop hok hedged q_s K B.
  { exact (hr _ _ _). }
  have hb hop hok K :
      slh_charge_both hop hok hedged q_s K A = slh_charge_both hop hok hedged q_s K B.
  { by rewrite /slh_charge_both !ht. }
  have hw a : slh_wots_terms a hedged q_s A = slh_wots_terms a hedged q_s B.
  { rewrite /slh_wots_terms.
    apply: congr2; last first.
    - apply: eq_big_nat => i _. exact (hr2 _ _ _ _).
    - apply: congr2; last exact (hr2 _ _ _ _).
      apply: congr2; [exact (hr _ _ _) | exact (hr2 _ _ _ _)]. }
  rewrite /slh_stateless_cost !hb hw ht.
  do 6 (apply: congr2; first reflexivity).
  apply: congr2; [exact (hr _ _ _) | reflexivity].
Qed.

Lemma shrincs_sl_sim_sep L :
  fseparate (shrincs_sl_locations L) sim_locations.
Proof. by have [_ hs _] := shrincs_sl_separate L. Qed.

Section Stateless.
Context (hedged : bool) (q_s q_h : nat) (L : Locations)
  (c : raw_code (shrincs_message × shrincs_signature))
  (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c).

Definition shrincs_sl_open_cost :=
  slh_pair_open_cost hedged q_s _ _ (shrincs_sl_body_valid hedged q_s q_h L c vc)
    (shrincs_sl_sim_sep L).

Lemma shrincs_sl_opening :
  Pr' (slh_canonical_forger _ _ (shrincs_sl_body_valid hedged q_s q_h L c vc) ∘
    slh_strong_cover hedged q_s) true <= shrincs_sl_open_cost.
Proof.
  have [hc _ ho] := shrincs_sl_separate L.
  apply: (slh_pair_residual _ _ _ _ _ _ hc ho).
  exact (shrincs_sl_support hedged q_s q_h (shrincs_sl_private L)
    (shrincs_sl_pi L ∙ c) (mcode_valid (f := shrincs_sl_pi L) vc)
    (shrincs_sl_private_outside L)).
Qed.

Definition shrincs_same_sl_bound :=
  slh_stateless_cost hedged q_s
    (shrincs_forger hedged L c vc ∘ shrincs_sl_router hedged q_s q_h)
    shrincs_sl_open_cost.

Theorem shrincs_same_stateless_terms :
  let A := shrincs_forger hedged L c vc in
  let f := same_fresh (shrincs_rom_scheme hedged) in
  Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some true) true) true <=
    shrincs_same_sl_bound.
Proof.
  cbv zeta.
  have he := shrincs_sl_alpha hedged q_s q_h L c vc.
  rewrite (shrincs_sl_route_probability _ hedged q_s q_h (shrincs_forger hedged L c vc)
    (pack_valid (shrincs_forger hedged L c vc))).
  rewrite /shrincs_same_sl_bound (shrincs_sl_cost_alpha _ _ _ _ _ he).
  fold (shrincs_sl_router hedged q_s q_h).
  rewrite he.
  apply: le_trans (slh_strong_ladder hedged q_s _ _ _) _.
  exact: slh_stateless_cost_mono shrincs_sl_opening.
Qed.

End Stateless.
