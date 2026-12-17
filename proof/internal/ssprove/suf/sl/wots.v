(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.wots

    Close the WOTS branch for any terminal freshness predicate. The
    final key filter still rejects every accepted chain forgery, so
    the bound consists of the original public games at the same caps. *)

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
From Shrincs.internal.ssprove.suf.sl Require Import world.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma slh_key_exit allow hedged q_s (K : slh_filter) :
  (forall xs keys0 pk cm sg, size xs = ud_fcap ->
    K (ud_fkeys true pk.1 xs keys0) pk cm sg = false) ->
  perfect slh_interface (slh_key_game allow hedged q_s K)
    (slh_key_game allow hedged q_s (fun _ _ _ _ => false)).
Proof.
  move=> hK.
  apply: (slh_recheck_games _ _ _ _ _ pinv).
  - split; last exact: pinv_initial.
    move=> s1 s2; split.
    + move=> hi l _ _. exact: pinv_get l s1 s2 hi.
    + move=> hi l v h1 h2.
      apply: (pinv_put l v) => //.
      apply/negP => /eqP e.
      move: h1; rewrite -e => /negP; apply.
      exact: slh_state_in_locations.
  - split; first exact: pinv_get.
    move=> log. apply: pinv_put. reflexivity.
  - move=> id S T x ho.
    fmap_invert ho.
    + case: x.
      apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_gen hedged q_s true K)).
      apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_gen hedged q_s true _)).
      exact: pinv_gen.
    + apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_sign hedged q_s true K x)).
      apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_sign hedged q_s true _ x)).
      exact: (r_code_stable pinv _ (pinv_sign_stable hedged q_s x)).
    + apply: (rhl_eq_l _ _ _ _ _ (slh_pk_game_check hedged q_s true K x)).
      apply: (rhl_eq_r _ _ _ _ _ (slh_pk_game_check hedged q_s true _ x)).
      exact: (pinv_check K x hK).
Qed.

#[local] Open Scope ring_scope.

Lemma slh_key_zero allow hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_key_game allow hedged q_s (fun _ _ _ _ => false))%sep true = 0.
Proof.
  apply: (terminal_adversary_zero (slh_message × slh_signature) slh_CHECK).
  - exists c. exact: slh_forger_run.
  - move=> cand h.
    rewrite /slh_key_game slh_recheck_check /slh_check_op slh_pk_resolve_check.
    by rewrite /slh_recheck_body Pr_code_get Pr_code_put slh_check_false_zero.
Qed.

Definition slh_wots_terms allow hedged q_s (A : nom_package) :=
  AdvOf (smtcr.SMTCR_game shrincs_thf (ph_cls ptcr_hop) (ph_p ptcr_hop))
    (A ∘ slh_ptcr_with allow ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2) +
  AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ slh_pre_with allow pcand hedged q_s slh_wots_K1) ∘
      R_batch_pre shrincs_thf ud_pin ud_fqueries) +
  AdvOf (SMUD_game shrincs_thf slh_wots_chain_class ud_fcap)
    ((A ∘ slh_world_red allow hedged q_s slh_wf_view_filter) ∘
      R_batch_ud shrincs_thf ud_pin ud_fqueries) +
  \sum_(0 <= s < ud_fpos)
    AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (size ud_chains))
      ((A ∘ slh_position_red allow hedged q_s s slh_wf_view_filter) ∘
        R_batch_ud shrincs_thf ud_pin (ud_queries s)).

Theorem slh_wots_with_bound allow hedged q_s LA c vc :
  Pr' (slh_canonical_forger LA c vc ∘
    slh_filtered_with allow hedged q_s (slh_view_K slh_wf_view_filter))%sep true <=
  slh_wots_terms allow hedged q_s (slh_canonical_forger LA c vc).
Proof.
  pose A := slh_canonical_forger LA c vc.
  pose V := slh_wf_view_filter.
  apply: le_trans (pr_le_perfect _ _ A (slh_position_start allow hedged q_s V)) _.
  apply: le_trans (pr_le_adv (slh_position_game allow hedged q_s 0 V)
    (slh_position_game allow hedged q_s ud_fpos V) A) _.
  have hl := slh_position_ladder allow hedged q_s V A ud_fpos (leqnn ud_fpos).
  have hf := pr_le_adv (slh_position_game allow hedged q_s ud_fpos V)
    (slh_world_game allow hedged q_s true V) A.
  rewrite Adv_sym slh_world_adv in hf.
  have hk := pr_le_perfect _ _ A (slh_world_keys allow hedged q_s V).
  have hp := pr_le_adv (slh_key_game allow hedged q_s slh_wots_K1)
    (slh_key_game allow hedged q_s (slh_pre_hybrid pcand slh_wots_K1 false)) A.
  rewrite slh_pre_with_adv in hp.
  have ht := pr_le_adv (slh_key_game allow hedged q_s slh_wots_K2)
    (slh_key_game allow hedged q_s (slh_ptcr_hybrid ptcr_hop slh_wots_K2 false)) A.
  rewrite (slh_ptcr_with_adv allow ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2 A) in ht.
  apply: le_trans (chain5 hl hf hk hp ht) _.
  rewrite /slh_wots_terms.
  do 3 apply: lerD _ (lexx _).
  rewrite -[X in _ <= X]add0r lerD2r.
  apply: le_trans (pr_le_perfect _ _ A
    (slh_key_exit allow hedged q_s slh_wots_K3 slh_wots_K3_exit)) _.
  by rewrite /A slh_key_zero.
Qed.
