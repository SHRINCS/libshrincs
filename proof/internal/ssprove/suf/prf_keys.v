(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.prf_keys

    The literal experiment and the typed keyed model agree for every
    freshness predicate. A single simulation then handles both sides of
    the shared secret-derivation PRF replacement. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.schedule
  prf.reduction prf.literal_relation prf.literal_simulation
  prf.literal_sign_simulation prf.keys_simulation.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma shrincs_logged_literal_common : shrincs_logged_common shrincs_prf_literal_inv.
Proof.
  split.
  - move=> l hl s0 s1 [hi _].
    apply: hi.
    by fmap_invert hl; fmap_solve.
  - move=> l v hl.
    apply: shrincs_prf_literal_put.
    by fmap_invert hl.
Qed.

Lemma r_shrincs_logged_literal_forge hedged accept bit candidate :
  ⊢ ⦃ fun '(s0,s1) => shrincs_prf_literal_inv (s0,s1) ⦄
    forge_body (shrincs_rom_scheme hedged) accept bit candidate ≈
    shrincs_logged_forge accept None bit candidate
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ shrincs_prf_literal_inv (s0,s1) ⦄.
Proof.
  rewrite /forge_body /shrincs_logged_forge.
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) =>
    y0 = y1 /\ shrincs_prf_literal_inv (s0,s1)).
  - apply: (r_shrincs_logged_check shrincs_prf_literal_inv (shrincs_secret × bytes 48)
      3000 snd accept candidate shrincs_logged_literal_common).
    move=> s0 s1 hi.
    have hs := shrincs_prf_literal_read s0 s1 _ _ hi erefl erefl.
    change (omap snd (get_heap s0 shrincs_prf_literal_st_loc) =
      omap shrincs_prf_pk (get_heap s1 shrincs_prf_st_loc)).
    case: (get_heap s0 shrincs_prf_literal_st_loc) hs => [[sk pk]|];
      case: (get_heap s1 shrincs_prf_st_loc) => [[tab [kp [pk' [sp next]]]]|] //.
    by move=> [ks [-> _ _ _]].
  - move=> y0 y1.
    apply r_ret.
    by move=> s0 s1 [-> hi].
Qed.

Lemma shrincs_logged_literal_perfect (accept : shrincs_freshness) hedged q_s q_h bit :
  perfect shrincs_prf_interface
    (experiment (shrincs_rom_scheme hedged) accept q_s q_h bit)
    (shrincs_logged_keyed accept hedged q_s q_h bit).
Proof.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ shrincs_prf_literal_inv).
  - change (Invariant (locations (shrincs_rom_scheme hedged))
      (shrincs_logged_locations shrincs_prf_locations) shrincs_prf_literal_inv).
    apply: (shrincs_logged_invariant _ _ _ _ _
      (shrincs_prf_literal_invariant hedged q_s q_h bit)).
    + by move=> n; rewrite /locations domm_union in_fsetU negb_or => /andP [].
    + by move=> n; rewrite /shrincs_logged_locations domm_union in_fsetU negb_or => /andP [].
  - intros id S T arg has.
    rewrite /shrincs_logged_keyed.
    fmap_invert has.
    + rewrite shrincs_logged_genE /shrincs_keyed_game shrincs_prf_resolve_gen.
      rewrite /experiment /resolve /= coerce_kleisliE.
      exact: r_shrincs_prf_literal_gen.
    + rewrite shrincs_logged_signE /shrincs_keyed_game shrincs_prf_resolve_sign.
      rewrite /experiment /resolve /= coerce_kleisliE /sign_body.
      exact: (r_shrincs_logged_sign _ _ _ _ shrincs_logged_literal_common
        (r_shrincs_prf_literal_sign hedged q_s arg)).
    + rewrite shrincs_logged_hashE /shrincs_keyed_game shrincs_prf_resolve_hash.
      rewrite /experiment /resolve /= coerce_kleisliE.
      exact: r_shrincs_prf_literal_hash.
    + rewrite shrincs_logged_forgeE /experiment /resolve /= coerce_kleisliE.
      exact: r_shrincs_logged_literal_forge.
Qed.

Lemma shrincs_logged_keys_common : shrincs_logged_common shrincs_prf_keys_inv.
Proof.
  split.
  - move=> l hl s0 s1 [hi _].
    apply: hi.
    by fmap_invert hl; fmap_solve.
  - move=> l v hl.
    apply: shrincs_prf_keys_inv_put.
    by fmap_invert hl.
Qed.

Lemma shrincs_logged_sign_link (c : raw_code ('option shrincs_signature)) cm p :
  code_link (answer ← c ;; record_return (shrincs_rom_scheme false) cm answer) p =
    (answer ← code_link c p ;; record_return (shrincs_rom_scheme false) cm answer).
Proof.
  rewrite code_link_bind.
  congr (bind _ _).
  apply: functional_extensionality => answer.
  exact: shrincs_record_link.
Qed.

(** The real backend implements the keyed schedule and the ideal backend
    the uniform schedule, with an identical SIGN continuation in both. *)
Lemma shrincs_logged_keys_perfect accept hedged q_s q_h bit (real : bool) vk :
  perfect shrincs_prf_interface
    (shrincs_logged_prf _ (shrincs_prf_experiment [interface]
      (fun pp sp => if real then shrincs_prf_keyed_keys pp sp
                    else shrincs_prf_uniform_keys pp sp)
      (dBytes 16) shrincs_prf_keyed_randomizer vk
      (valid_scheme _ _ _ _ (prog_valid (dBytes 16)))
      (shrincs_prf_keyed_randomizer_valid shrincs_prf_locations [interface])
      hedged q_s q_h bit) (fsubmapxx _) accept None bit)
    (shrincs_logged_R_prf accept hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf shrincs_prf_budget real).
Proof.
  rewrite /shrincs_logged_R_prf.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ shrincs_prf_keys_inv).
  - change (Invariant (shrincs_logged_locations shrincs_prf_locations)
      (unionm (unionm (shrincs_logged_locations shrincs_prf_locations)
        (loc (R_prf_memo shrincs_khf_prf shrincs_prf_budget)))
        (loc (prf.PRF_game shrincs_khf_prf shrincs_prf_budget real)))
      shrincs_prf_keys_inv).
    rewrite -unionmA.
    apply: (shrincs_logged_invariant _ _ _ _ _
      (shrincs_prf_keys_inv_invariant shrincs_prf_budget real)).
    + by move=> n; rewrite /shrincs_logged_locations domm_union in_fsetU negb_or => /andP [].
    + move=> n.
      rewrite /shrincs_logged_locations 2!domm_union 2!in_fsetU 2!negb_or.
      by move=> /andP [/andP [hl _] hr]; rewrite domm_union in_fsetU negb_or hl hr.
  - intros id S T arg has.
    fmap_invert has.
    + rewrite !resolve_link !shrincs_logged_genE /shrincs_R_prf_memo
        !shrincs_prf_resolve_gen.
      apply: r_shrincs_prf_keys_gen.
      exact: (r_shrincs_prf_keys_table real).
    + rewrite !resolve_link !shrincs_logged_signE /shrincs_R_prf_memo
        !shrincs_prf_resolve_sign !shrincs_logged_sign_link.
      apply: r_shrincs_logged_sign shrincs_logged_keys_common _.
      exact: r_shrincs_prf_keys_sign.
    + rewrite !resolve_link !shrincs_logged_hashE /shrincs_R_prf_memo
        !shrincs_prf_resolve_hash.
      apply: r_shrincs_prf_keys_common.
      unfold path_rom.hash_body, path_rom.shared_lookup.
      ssprove_valid.
    + rewrite !resolve_link !shrincs_logged_forgeE !shrincs_logged_forge_link.
      apply: r_shrincs_logged_forge shrincs_logged_keys_common _.
      move=> s0 s1 [hi _].
      by rewrite (hi shrincs_prf_st_loc (ltac:(fmap_solve))).
Qed.

Lemma shrincs_logged_prf_advantage (accept : shrincs_freshness) hedged q_s q_h bit
    (A : nom_package)
    (va : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Adv (experiment (shrincs_rom_scheme hedged) accept q_s q_h bit)
      (shrincs_logged_sampledkey accept hedged q_s q_h bit) A =
  AdvOf (prf.PRF_game shrincs_khf_prf shrincs_prf_budget)
      (A ∘ shrincs_logged_R_prf accept hedged q_s q_h bit).
Proof.
  have hr : perfect shrincs_prf_interface (shrincs_logged_keyed accept hedged q_s q_h bit)
      (shrincs_logged_R_prf accept hedged q_s q_h bit ∘
        prf.PRF_game shrincs_khf_prf shrincs_prf_budget true).
  { exact: (shrincs_logged_keys_perfect accept hedged q_s q_h bit true
      (shrincs_prf_keyed_keys_valid shrincs_prf_locations [interface])). }
  have hi : perfect shrincs_prf_interface (shrincs_logged_sampledkey accept hedged q_s q_h bit)
      (shrincs_logged_R_prf accept hedged q_s q_h bit ∘
        prf.PRF_game shrincs_khf_prf shrincs_prf_budget false).
  { exact: (shrincs_logged_keys_perfect accept hedged q_s q_h bit false
      (shrincs_prf_uniform_keys_valid shrincs_prf_locations [interface])). }
  rewrite (Adv_perfect_l (shrincs_logged_literal_perfect accept hedged q_s q_h bit)).
  by rewrite (Adv_perfect_l hr) (Adv_perfect_r hi) Adv_reduction.
Qed.
