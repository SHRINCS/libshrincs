(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sl.public

    The stateless SAME bound with the public games and caps written out.
    Each pair of ordinary and binding TCR terms splits on the projected
    attempt log. The chain binding scan precedes the WOTS hybrids and
    uses the same class and cap as the later chain TCR reduction. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  games.static_batch games.static_pre_batch.
From mathcomp Require Import reals distr.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.slh Require Import params games wots.pk_hop
  fors.sim_reduction fors.forger_form fors.cover fors.branch fors.branch_accept
  fors.roots_hop fors.leaf_hop fors.tree_hop_ok fors.filtered_pr
  fors.ideal_filtered fors.sim_data fors.real_split ud.games ud.base ud.wf ud.reduction ud.final
  ud.pre ud.ptcr ud.pwit ud.pfresh ud.gen_ideal ud.wots_branch ud.model ud.tables.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop.
From Shrincs.internal.ssprove.shrincs Require Import
  prf.experiment theorem.
From Shrincs.internal.ssprove.suf Require Import games prf_games.
From Shrincs.internal.ssprove.suf.sl Require Import
  recheck router tcr ud world wots rigid cases candidate charge ladder
  separation opening bound.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Local Opaque slh_wots_count slh_fors_secret_count expn ud_chains
  slh_tcr_with slh_hybrid shrincs_forger shrincs_sl_router
  shrincs_itsr_game slh_itsr_reduction slh_pair_dspr slh_pair_open_tcr
  smtcr.SMTCR_game SMUD_game SMPRE_game.

Lemma shrincs_sl_chain_cap :
  hop_p slh_strong_chain = (slh_wots_count * 35 * 15)%nat.
Proof.
  exact (mulnA slh_wots_count 35 15).
Qed.

Theorem shrincs_same_sl_public hedged q_s q_h L c vc :
  let A := shrincs_forger hedged L c vc in
  let f := same_fresh (shrincs_rom_scheme hedged) in
  let B := (A ∘ shrincs_sl_router hedged q_s q_h)%sep in
  let v := shrincs_sl_body_valid hedged q_s q_h L c vc in
  let D := slh_pair_dspr hedged q_s _ _ v (shrincs_sl_sim_sep L) in
  let T := slh_pair_open_tcr hedged q_s _ _ v (shrincs_sl_sim_sep L) in
  let pk a := slh_tcr_with a pk_hop pk_hop_ok hedged q_s slh_k0 in
  let tree a := slh_tcr_with a slh_strong_tree slh_strong_tree_ok
    hedged q_s (slh_hybrid pk_hop slh_k0 false) in
  let roots a := slh_tcr_with a slh_fors_roots_hop slh_fors_roots_hop_ok
    hedged q_s (slh_k2 slh_strong_k1) in
  let leaf a := slh_tcr_with a slh_fors_leaf_hop slh_fors_leaf_hop_ok
    hedged q_s (slh_k3 slh_strong_k1) in
  let chain := slh_tcr_with slh_allow_repeat slh_strong_chain slh_strong_chain_ok
    hedged q_s (slh_k4 slh_strong_k1) in
  let W := slh_wots_count in
  let F := slh_fors_secret_count in
  let H := (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat in
  Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some true) true) true <=
  (AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class W) (B ∘ pk slh_new_input) +
   AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class W) (B ∘ pk slh_old_input)) +
  ((AdvOf (SMTCR_game shrincs_thf slh_tree_class H) (B ∘ tree slh_new_input) +
    AdvOf (SMTCR_game shrincs_thf slh_tree_class H) (B ∘ tree slh_old_input)) +
  ((AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class (W * 35 * 15)%nat)
      (B ∘ slh_ptcr_with slh_allow_repeat ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2) +
    AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class (W * 35 * 15)%nat)
      ((B ∘ slh_pre_with slh_allow_repeat pcand hedged q_s slh_wots_K1) ∘
        R_batch_pre shrincs_thf ud_pin ud_fqueries) +
    AdvOf (SMUD_game shrincs_thf slh_wots_chain_class (W * 35 * 15)%nat)
      ((B ∘ slh_world_red slh_allow_repeat hedged q_s slh_wf_view_filter) ∘
        R_batch_ud shrincs_thf ud_pin ud_fqueries) +
    \sum_(0 <= s < 15)
      AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (W * 35)%nat)
        ((B ∘ slh_position_red slh_allow_repeat hedged q_s s slh_wf_view_filter) ∘
          R_batch_ud shrincs_thf ud_pin (ud_queries s))) +
  ((AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
      (B ∘ roots slh_new_input) +
    AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
      (B ∘ roots slh_old_input)) +
  ((AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class F) (B ∘ leaf slh_new_input) +
    AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class F) (B ∘ leaf slh_old_input)) +
  (AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class (W * 35 * 15)%nat)
     (B ∘ chain) +
  (AdvOf (shrincs_itsr_game q_s) (B ∘ slh_itsr_reduction slh_strong_acc hedged q_s) +
  (dspr.AdvOf (shrincs_fors_dspr_game F) D +
   3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class F) T))))))).
Proof.
  have hb := shrincs_same_stateless_terms hedged q_s q_h L c vc.
  rewrite /shrincs_same_sl_bound /slh_stateless_cost /slh_charge_both
    /slh_charge /slh_wots_terms in hb.
  rewrite slh_ptcr_hop_p in hb.
  rewrite slh_ud_chain_cap in hb.
  rewrite slh_ud_leg_cap in hb.
  rewrite slh_fors_roots_hop_p in hb.
  rewrite slh_fors_leaf_hop_p in hb.
  rewrite shrincs_sl_chain_cap in hb.
  exact hb.
Qed.
