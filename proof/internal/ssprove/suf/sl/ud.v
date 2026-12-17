(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.ud

    The position hybrids use the same tables, targets and queries as in
    the EU proof. Only the terminal membership test changes. *)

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

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma slh_recheck_handlers (P Q : game slh_interface) hp hq allow :
  resolve P (mkopsig slh_GEN 'unit slh_public_key) tt =
    resolve Q (mkopsig slh_GEN 'unit slh_public_key) tt ->
  (forall x, resolve P (mkopsig slh_SIGN slh_message ('option slh_signature)) x =
    resolve Q (mkopsig slh_SIGN slh_message ('option slh_signature)) x) ->
  (forall c, resolve P slh_check_op c = resolve Q slh_check_op c) ->
  perfect slh_interface (slh_recheck P hp allow) (slh_recheck Q hq allow).
Proof.
  move=> hg hs hc.
  eapply (slh_recheck_eq P Q hp hq allow).
  move=> o x ho.
  fmap_invert ho.
  - by case: x.
  - exact: hs.
  - exact: hc.
Qed.

Definition slh_position_game allow hedged q_s s V :=
  slh_recheck (slh_ud_game hedged q_s s V) erefl allow.

Definition slh_position_red allow hedged q_s s V :=
  slh_recheck (R_slh_ud hedged q_s s V) erefl allow.

Local Opaque slh_sample_keys slh_secret_schedule slh_ud_schedule ud_chains
  ud_hybrid_schedule ud_block sample_seq keys_stack dBytes ud_root ud_lookup
  slh_ud_game R_slh_ud slh_ud_gen_body slh_ud_red_gen slh_gen_body slh_sign_body
  slh_filtered_game slh_filtered_check slh_ud_check slh_ud_sign_body.

Lemma slh_position_start allow hedged q_s V :
  perfect slh_interface (slh_filtered_with allow hedged q_s (slh_view_K V))
    (slh_position_game allow hedged q_s 0 V).
Proof.
  apply: slh_recheck_handlers.
  - exact: etrans (slh_gen_resolve hedged q_s (slh_view_K V))
      (esym (etrans (slh_ud_game_gen hedged q_s 0 V) ud_gen_body_empty)).
  - move=> x.
    exact: etrans (slh_sign_resolve hedged q_s (slh_view_K V) x)
      (esym (etrans (slh_ud_game_sign hedged q_s 0 V x)
        (ud_sign_body_empty hedged q_s x))).
  - move=> x.
    exact: etrans (slh_check_resolve hedged q_s (slh_view_K V) x)
      (esym (etrans (slh_ud_game_check hedged q_s 0 V x) (ud_check_empty V x))).
Qed.

Lemma slh_position_sep : fseparate slh_locations ud_service_locs.
Proof. by fmap_solve. Qed.

Lemma slh_position_inv :
  Invariant slh_locations (unionm slh_locations ud_service_locs) ud_inv.
Proof.
  cbv beta delta [ud_inv].
  ssprove_invariant.
  by cbv beta delta [ud_rel].
Qed.

Lemma slh_position_log : slh_log_stable ud_inv.
Proof.
  split.
  - move=> s0 s1 [hi _]. apply: hi. by fmap_solve.
  - move=> log. apply: ud_inv_put. reflexivity.
Qed.

Lemma slh_position_ideal allow hedged q_s s V (hlt : s < 256) :
  perfect slh_interface (slh_position_game allow hedged q_s s.+1 V)
    (slh_position_red allow hedged q_s s V ∘ ud_G s false).
Proof.
  apply: (slh_recheck_reduction _ _ _ _ _ _ ud_inv).
  - exact: slh_position_sep.
  - exact: slh_position_inv.
  - exact: slh_position_log.
  - move=> id S T x ho.
    rewrite resolve_link.
    fmap_invert ho.
    + case: x. exact: (ud_gen_sim s hedged q_s V hlt).
    + exact: (ud_sign_sim s hedged q_s V x (val (ud_G s false))).
    + exact: (ud_check_sim s hedged q_s V x (val (ud_G s false))).
Qed.

Lemma slh_position_real allow hedged q_s s V
    (hlt : s < 256) (hs : s < slh_chain_base.-1) :
  perfect slh_interface (slh_position_game allow hedged q_s s V)
    (slh_position_red allow hedged q_s s V ∘ ud_G s true).
Proof.
  apply: (slh_recheck_reduction _ _ _ _ _ _ (ud_inv_real s)).
  - exact: slh_position_sep.
  - change (Invariant slh_locations (unionm slh_locations ud_service_locs)
      (ud_inv_real s)).
    cbv beta delta [ud_inv_real].
    ssprove_invariant.
    by cbv beta delta [ud_rel_real].
  - split.
    + apply: ud_real_get. by fmap_solve.
    + move=> log. apply: ud_real_put. reflexivity.
  - move=> id S T x ho.
    rewrite resolve_link.
    fmap_invert ho.
    + case: x. exact: (ud_gen_real_sim s hedged q_s V hlt hs).
    + exact: (ud_sign_real_sim s hedged q_s V x (val (ud_G s true))).
    + exact: (ud_check_real_sim s hedged q_s V x (val (ud_G s true))).
Qed.

Lemma slh_position_adv allow hedged q_s s V (hs : s < slh_chain_base.-1)
    (A : adversary slh_interface) :
  Adv (slh_position_game allow hedged q_s s V)
    (slh_position_game allow hedged q_s s.+1 V) A =
  AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (size ud_chains))
    ((A ∘ slh_position_red allow hedged q_s s V) ∘
      R_batch_ud shrincs_thf ud_pin (ud_queries s)).
Proof.
  have hlt : s < 256 := leq_trans hs (isT : slh_chain_base.-1 <= 256).
  rewrite (Adv_perfect_l (slh_position_real allow hedged q_s s V hlt hs)).
  rewrite (Adv_perfect_r (slh_position_ideal allow hedged q_s s V hlt)).
  rewrite Adv_reduction /ud_G.
  rewrite (Adv_perfect_l (R_batch_ud_real shrincs_thf (slh_wots_position_class s)
    (size ud_chains) ud_pin (ud_queries s))).
  rewrite (Adv_perfect_r (R_batch_ud_ideal shrincs_thf (slh_wots_position_class s)
    (size ud_chains) ud_pin (ud_queries s))).
  exact: Adv_reduction.
Qed.

Lemma slh_position_ladder allow hedged q_s V (A : adversary slh_interface) n :
  n <= slh_chain_base.-1 ->
  (Adv (slh_position_game allow hedged q_s 0 V)
       (slh_position_game allow hedged q_s n V) A <=
    \sum_(0 <= s < n)
      AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s) (size ud_chains))
        ((A ∘ slh_position_red allow hedged q_s s V) ∘
          R_batch_ud shrincs_thf ud_pin (ud_queries s)))%R.
Proof.
  elim: n => [|n ih] hn; first by rewrite Adv_same big_geq.
  eapply le_trans;
    first exact: (Adv_triangle (G2 := slh_position_game allow hedged q_s n V)).
  rewrite big_nat_recr //=.
  apply: lerD; first exact: ih (ltnW hn).
  by rewrite (slh_position_adv allow hedged q_s n V hn A).
Qed.
