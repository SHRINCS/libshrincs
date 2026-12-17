(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.route

    The stateless route preserves probabilities for every transcript
    predicate. The component game omits the EU message restriction.
    The router takes responsibility for the attempt and return logs. *)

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

From Shrincs.internal.ssprove.suf.sl Require Import router terminal.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.


Lemma r_shrincs_sl_record q_s cm answer :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    record_return (shrincs_rom_scheme false) cm answer ≈
    record_return (shrincs_rom_scheme false) cm answer
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
  have hv : ValidCode [fmap shrincs_returned_loc] [interface]
      (record_return (shrincs_rom_scheme false) cm answer).
  { rewrite /record_return. ssprove_valid. }
  apply: (r_reflexivity_alt (shrincs_stateless_inv q_s 0) _ hv).
  - move=> l hl s0 s1 [[[[[hi _] _] _] _] _].
    apply: hi. fmap_invert hl. fmap_solve.
  - move=> l v hl.
    fmap_invert hl.
    apply: put_pre_cond_conj.
    + apply: shrincs_stateless_core_inv_put. reflexivity.
    + apply: put_pre_cond_rel_app. reflexivity.
Qed.

Lemma shrincs_sl_route_perfect accept hedged q_s q_h :
  perfect shrincs_prf_interface
    (shrincs_logged_post_prf accept hedged q_s q_h (Some true) true)
    (shrincs_R_logged_stateless accept hedged q_s q_h ∘
      slh_acc_game (slh_repeat_accept slh_k0) hedged q_s).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ (shrincs_stateless_inv q_s 0)).
  - change (Invariant shrincs_sl_locs (unionm shrincs_sl_locs slh_locations)
      (shrincs_stateless_inv q_s 0)).
    apply: (shrincs_logged_invariant _ _ _ _ _
      (shrincs_stateless_inv_invariant q_s)).
    + exact: shrincs_logged_outside.
    + exact: shrincs_logged_outside_link.
  - move=> id S T arg has.
    rewrite /shrincs_logged_post_prf resolve_link.
    fmap_invert has.
    + rewrite shrincs_sl_resolve_prefix; first by fmap_solve.
      rewrite shrincs_sl_prefix_link; first by fmap_solve.
      rewrite /shrincs_sl_prefix !shrincs_logged_genE /shrincs_post_prf_game
        shrincs_prf_resolve_gen.
      have hr : resolve (shrincs_R_stateless hedged q_s q_h)
          (mkopsig path_rom.GEN shrincs_setup (bytes 48)) arg =
          shrincs_stateless_gen_body arg.
      { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
      rewrite hr.
      exact: r_shrincs_stateless_gen.
    + rewrite shrincs_sl_resolve_prefix; first by fmap_solve.
      rewrite shrincs_sl_prefix_link; first by fmap_solve.
      rewrite /shrincs_sl_prefix !shrincs_logged_signE /shrincs_post_prf_game
        shrincs_prf_resolve_sign shrincs_logged_sign_link.
      have hr : resolve (shrincs_R_stateless hedged q_s q_h)
          (mkopsig path_rom.SIGN (shrincs_message × 'bool)
            ('option shrincs_signature)) arg = shrincs_stateless_sign_body hedged q_s arg.
      { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
      rewrite hr.
      eapply r_bind; first exact: r_shrincs_stateless_sign.
      move=> y0 y1.
      eapply (r_fact (y0 = y1) (fun '(s0,s1) =>
        y0 = y1 /\ shrincs_stateless_inv q_s 0 (s0,s1)));
        first by move=> s0 s1 [he _].
      move=> ->.
      eapply rpre_weaken_rule; first exact: r_shrincs_sl_record.
      by move=> s0 s1 [_ hi].
    + rewrite shrincs_sl_resolve_prefix; first by fmap_solve.
      rewrite shrincs_sl_prefix_link; first by fmap_solve.
      rewrite /shrincs_sl_prefix !shrincs_logged_hashE /shrincs_post_prf_game
        shrincs_prf_resolve_hash.
      have hr : resolve (shrincs_R_stateless hedged q_s q_h)
          (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) arg =
          path_rom.hash_body (shrincs_rom_scheme false) q_h arg.
      { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
      rewrite hr.
      rewrite (code_link_scheme shrincs_prf_locations _ _ _
        (ltac:(rewrite /path_rom.hash_body /path_rom.shared_lookup; ssprove_valid))).
      { rewrite /path_rom.hash_body /path_rom.shared_lookup. ssprove_valid. }
      exact: r_shrincs_stateless_hash.
    + rewrite shrincs_logged_forgeE shrincs_sl_resolve_forge.
      exact: r_shrincs_sl_forge.
Qed.

Theorem shrincs_sl_route_probability accept hedged q_s q_h (A : nom_package)
    (VA : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h (Some true) true)%sep true =
  Pr' ((A ∘ shrincs_R_logged_stateless accept hedged q_s q_h) ∘
    slh_acc_game (slh_repeat_accept slh_k0) hedged q_s)%sep true.
Proof.
  rewrite (@perfect_Pr _ _ _ A VA (shrincs_sl_route_perfect accept hedged q_s q_h)).
  by rewrite sep_link_assoc.
Qed.
