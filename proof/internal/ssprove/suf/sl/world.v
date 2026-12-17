(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.world

    The final undetectability hop and the two chain hops, with
    caller-selected terminal freshness. The terminal rewrite takes place
    after the position sampling and the static batches. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.lib Require Import toolkit.probability toolkit.sample_seq
  games.static_batch games.static_pre_batch.
From Shrincs.internal.ssprove.slh Require Import params bridge.model bridge.table
  wots.classes wots.schedule sampling.rhl_eq sampling.hop sampling.hop_resolve
  ud.model ud.games ud.tables ud.core ud.static ud.reduction ud.resolve ud.gen_ideal
  ud.real_inv ud.gen_real ud.perfect ud.perfect_real ud.base ud.final ud.pre ud.ptcr
  ud.puniverse ud.pfresh ud.wf ud.pexit ud.pwit ud.pinv ud.pzero ud.wots_branch.
From Shrincs.internal.ssprove.suf.sl Require Import recheck filtered.
From Shrincs.internal.ssprove.lib Require Import games.canonical.
From Shrincs.internal.ssprove.suf.sl Require Import ud.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_world_game allow hedged q_s b V :=
  slh_recheck (slh_p_game hedged q_s b V) erefl allow.

Definition slh_world_red allow hedged q_s V :=
  slh_recheck (R_slh_final hedged q_s V) erefl allow.

Definition slh_key_game allow hedged q_s K :=
  slh_recheck (slh_pk_game hedged q_s true K) erefl allow.

Definition slh_pre_with allow cand hedged q_s K :=
  slh_recheck (R_slh_pre cand hedged q_s K) erefl allow.

Definition slh_ptcr_with allow hop hok hedged q_s K :=
  slh_recheck (R_slh_ptcr hop hok hedged q_s K) erefl allow.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes ud_root ud_lookup
  slh_ud_game R_slh_ud slh_ud_gen_body slh_ud_red_gen slh_gen_body slh_sign_body
  slh_filtered_game slh_filtered_check slh_ud_check slh_ud_sign_body.
Local Opaque slh_p_game slh_pk_game R_slh_final R_slh_ptcr R_slh_pre slh_p_gen_body
  slh_final_red_gen slh_model_root slh_model_sign.

Lemma slh_world_hop allow hedged q_s b V :
  perfect slh_interface (slh_world_game allow hedged q_s b V)
    (slh_world_red allow hedged q_s V ∘ ud_fG b).
Proof.
  apply: (slh_recheck_reduction _ _ _ _ _ _ ud_inv).
  - exact: slh_position_sep.
  - exact: slh_position_inv.
  - exact: slh_position_log.
  - move=> id S T x ho.
    rewrite resolve_link.
    fmap_invert ho.
    + case: x. exact: (ud_fgen_sim hedged q_s b V).
    + exact: (ud_fsign_sim hedged q_s b V x (val (ud_fG b))).
    + exact: (ud_fcheck_sim hedged q_s b V x (val (ud_fG b))).
Qed.

Lemma slh_world_start allow hedged q_s V :
  perfect slh_interface (slh_position_game allow hedged q_s ud_fpos V)
    (slh_world_game allow hedged q_s false V).
Proof.
  apply: (slh_recheck_games _ _ _ _ _ (fun '(s0,s1) => s0=s1)).
  - ssprove_invariant.
  - split; [by move=> h0 h1 -> | by move=> log h0 h1 ->].
  - move=> id S T x ho.
    fmap_invert ho.
    + case: x.
      apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_gen hedged q_s ud_fpos V)).
      apply: (rhl_eq_r _ _ _ _ _ (slh_p_game_gen hedged q_s false V)).
      exact: ud_fgen_false.
    + apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_sign hedged q_s ud_fpos V x)).
      apply: (rhl_eq_r _ _ _ _ _ (slh_p_game_sign hedged q_s false V x)).
      eapply rpost_weaken_rule; first apply rreflexivity_rule.
      by move=> [a h0] [b h1] [= -> ->].
    + apply: (rhl_eq_l _ _ _ _ _ (slh_ud_game_check hedged q_s ud_fpos V x)).
      apply: (rhl_eq_r _ _ _ _ _ (slh_p_game_check hedged q_s false V x)).
      eapply rpost_weaken_rule; first apply rreflexivity_rule.
      by move=> [a h0] [b h1] [= -> ->].
Qed.

Lemma slh_world_adv allow hedged q_s V (A : adversary slh_interface) :
  Adv (slh_world_game allow hedged q_s true V)
    (slh_position_game allow hedged q_s ud_fpos V) A =
  AdvOf (SMUD_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ slh_world_red allow hedged q_s V) ∘
      R_batch_ud shrincs_thf ud_pin ud_fqueries).
Proof.
  rewrite (Adv_perfect_l (slh_world_hop allow hedged q_s true V)).
  rewrite (Adv_perfect_r (perfect_trans (slh_world_start allow hedged q_s V)
    (slh_world_hop allow hedged q_s false V))) Adv_reduction /ud_fG.
  rewrite (Adv_perfect_l (R_batch_ud_real shrincs_thf slh_wots_chain_class ud_fcap
    ud_pin ud_fqueries)).
  rewrite (Adv_perfect_r (R_batch_ud_ideal shrincs_thf slh_wots_chain_class ud_fcap
    ud_pin ud_fqueries)).
  exact: Adv_reduction.
Qed.

Lemma slh_world_keys allow hedged q_s V :
  perfect slh_interface (slh_world_game allow hedged q_s true V)
    (slh_key_game allow hedged q_s (slh_p_K V)).
Proof.
  apply: slh_recheck_handlers.
  - exact: etrans (slh_p_game_gen hedged q_s true V)
      (esym (slh_pk_game_gen hedged q_s true (slh_p_K V))).
  - move=> x.
    exact: etrans (slh_p_game_sign hedged q_s true V x)
      (esym (slh_pk_game_sign hedged q_s true (slh_p_K V) x)).
  - move=> x.
    exact: etrans (slh_p_game_check hedged q_s true V x)
      (esym (slh_pk_game_check hedged q_s true (slh_p_K V) x)).
Qed.

Lemma slh_pre_with_perfect allow cand hedged q_s K b :
  perfect slh_interface (slh_key_game allow hedged q_s (slh_pre_hybrid cand K b))
    (slh_pre_with allow cand hedged q_s K ∘
      G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap ud_pin ud_fqueries b).
Proof.
  apply: (slh_recheck_reduction _ _ _ _ _ _ pre_inv).
  - change (fseparate slh_locations pre_service_locs). by fmap_solve.
  - change (Invariant slh_locations (unionm slh_locations pre_service_locs) pre_inv).
    cbv beta delta [pre_inv].
    ssprove_invariant.
    by cbv beta delta [pre_rel].
  - split.
    + apply: pre_inv_get. by fmap_solve.
    + move=> log. apply: pre_inv_put. reflexivity.
  - move=> id S T x ho.
    rewrite resolve_link.
    fmap_invert ho.
    + case: x. rewrite slh_pk_game_gen R_slh_pre_gen.
      eapply rpre_weaken_rule; first exact: (pre_gen_sim b).
      by move=> s0 s1 hi.
    + exact: (pre_sign_sim cand hedged q_s K x
        (val (G_batch_pre shrincs_thf slh_wots_chain_class ud_fcap
          ud_pin ud_fqueries b))).
    + exact: (pre_check_sim cand hedged q_s K b x).
Qed.

Lemma slh_pre_with_adv allow cand hedged q_s K (A : adversary slh_interface) :
  Adv (slh_key_game allow hedged q_s K)
    (slh_key_game allow hedged q_s (slh_pre_hybrid cand K false)) A =
  AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ slh_pre_with allow cand hedged q_s K) ∘
      R_batch_pre shrincs_thf ud_pin ud_fqueries).
Proof.
  have he := slh_pre_with_perfect allow cand hedged q_s K true.
  rewrite slh_pre_hybrid_true in he.
  rewrite (Adv_perfect_l he) (Adv_perfect_r
    (slh_pre_with_perfect allow cand hedged q_s K false)) Adv_reduction.
  rewrite (Adv_perfect_l (R_batch_pre_real shrincs_thf slh_wots_chain_class ud_fcap
    ud_pin ud_fqueries)).
  rewrite (Adv_perfect_r (R_batch_pre_ideal shrincs_thf slh_wots_chain_class ud_fcap
    ud_pin ud_fqueries)).
  exact: Adv_reduction.
Qed.

Lemma slh_ptcr_with_perfect allow hop hok hedged q_s K b :
  perfect slh_interface (slh_key_game allow hedged q_s (slh_ptcr_hybrid hop K b))
    (slh_ptcr_with allow hop hok hedged q_s K ∘
      smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) b).
Proof.
  apply: (slh_recheck_reduction _ _ _ _ _ _ (ptcr_inv hop)).
  - change (fseparate slh_locations slh_service_locs). by fmap_solve.
  - change (Invariant slh_locations (unionm slh_locations slh_service_locs)
      (ptcr_inv hop)).
    cbv beta delta [ptcr_inv].
    ssprove_invariant.
    by cbv beta delta [ptcr_rel].
  - split.
    + apply: ptcr_inv_get. by fmap_solve.
    + move=> log. apply: ptcr_inv_put. reflexivity.
  - move=> id S T x ho.
    rewrite resolve_link.
    fmap_invert ho.
    + case: x. exact: (ptcr_gen_sim hop hok hedged q_s K b).
    + exact: (ptcr_sign_sim hop hok hedged q_s K x
        (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop) b)).
    + exact: (ptcr_check_sim hop hok hedged q_s K b x).
Qed.

Lemma slh_ptcr_with_adv allow hop hok hedged q_s K (A : adversary slh_interface) :
  Adv (slh_key_game allow hedged q_s K)
    (slh_key_game allow hedged q_s (slh_ptcr_hybrid hop K false)) A =
  AdvOf (smtcr.SMTCR_game shrincs_thf (ph_cls hop) (ph_p hop))
    (A ∘ slh_ptcr_with allow hop hok hedged q_s K).
Proof.
  have he := slh_ptcr_with_perfect allow hop hok hedged q_s K true.
  rewrite slh_ptcr_hybrid_true in he.
  rewrite (Adv_perfect_l he)
    (Adv_perfect_r (slh_ptcr_with_perfect allow hop hok hedged q_s K false)).
  exact: Adv_reduction.
Qed.
