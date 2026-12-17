(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.prf_msg

    Replace the shared keyed message randomizer by one tagged random
    function. The original eager and lazy simulations already account for
    repeated inputs and charge at most one query per signing attempt.
    The logged reductions observe their answers only after SIGN returns. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.reduction
  prf.message_async prf.message_real prf.message_simulation.
From Shrincs.internal.ssprove.suf Require Import prf_games prf_lift prf_keys.
From SSProve.Crypt Require Import Async.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Lemma outside_logged L n :
  n \notin domm (shrincs_logged_locations L) -> n \notin domm L.
Proof. by rewrite /shrincs_logged_locations domm_union in_fsetU negb_or => /andP []. Qed.

Local Lemma outside_logged_link L P n :
  n \notin domm (unionm (shrincs_logged_locations L) P) ->
  n \notin domm (unionm L P).
Proof.
  rewrite 2!domm_union 2!in_fsetU 2!negb_or.
  by move=> /andP [/outside_logged hl hr]; rewrite hl hr.
Qed.

Lemma shrincs_logged_eager_common : shrincs_logged_common shrincs_prf_msg_eager_inv.
Proof.
  split.
  - move=> l hl s0 s1 [hi _].
    apply: hi.
    by fmap_invert hl; fmap_solve.
  - move=> l v hl.
    apply: shrincs_prf_msg_eager_put.
    by fmap_invert hl.
Qed.

Lemma shrincs_logged_eager_perfect accept hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_logged_sampledkey accept hedged q_s q_h bit)
    (shrincs_logged_R_async accept hedged q_s q_h bit ∘
      EAGER (fun _ : unit => dBytes 16)).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ shrincs_prf_msg_eager_inv).
  - change (Invariant (shrincs_logged_locations shrincs_prf_locations)
      (unionm (shrincs_logged_locations shrincs_prf_msg_async_locations)
        (loc (EAGER (fun _ : unit => dBytes 16)))) shrincs_prf_msg_eager_inv).
    apply: (shrincs_logged_invariant _ _ _ _ _
      (shrincs_prf_msg_eager_invariant hedged q_s q_h bit)).
    + exact: outside_logged.
    + exact: outside_logged_link.
  - intros id S T arg has.
    rewrite /shrincs_logged_sampledkey /shrincs_logged_R_async.
    fmap_invert has.
    + rewrite resolve_link !shrincs_logged_genE /shrincs_sampledkey_game
        shrincs_prf_resolve_gen shrincs_R_prf_msg_async_gen.
      exact: (r_shrincs_prf_msg_eager_gen shrincs_prf_uniform_keys
        (shrincs_prf_uniform_keys_valid emptym [interface])).
    + rewrite resolve_link !shrincs_logged_signE /shrincs_sampledkey_game
        shrincs_prf_resolve_sign shrincs_R_prf_msg_async_sign shrincs_logged_sign_link.
      apply: r_shrincs_logged_sign shrincs_logged_eager_common _.
      exact: r_shrincs_prf_msg_eager_sign.
    + rewrite resolve_link !shrincs_logged_hashE /shrincs_sampledkey_game
        shrincs_prf_resolve_hash shrincs_R_prf_msg_async_hash.
      exact: r_shrincs_prf_msg_eager_hash.
    + rewrite resolve_link !shrincs_logged_forgeE shrincs_logged_forge_link.
      apply: r_shrincs_logged_forge shrincs_logged_eager_common _.
      move=> s0 s1 hi.
      rewrite (shrincs_prf_msg_eager_state s0 s1 hi).
      by case: (get_heap s0 shrincs_prf_st_loc).
Qed.

Lemma shrincs_logged_msg_real_common q_s :
  shrincs_logged_common (shrincs_prf_msg_real_inv q_s 0).
Proof.
  split.
  - move=> l hl s0 s1 [hi _].
    apply: hi.
    by fmap_invert hl; fmap_solve.
  - move=> l v hl.
    apply: shrincs_prf_msg_real_inv_put.
    by fmap_invert hl.
Qed.

Lemma shrincs_logged_lazy_perfect accept hedged q_s q_h bit :
  perfect shrincs_prf_interface
    (shrincs_logged_R_async accept hedged q_s q_h bit ∘
      LAZY (fun _ : unit => dBytes 16))
    (shrincs_logged_R_prf_msg accept hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf_msg q_s true).
Proof.
  rewrite /shrincs_logged_R_prf_msg.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ (shrincs_prf_msg_real_inv q_s 0)).
  - change (Invariant
      (unionm (shrincs_logged_locations shrincs_prf_msg_async_locations)
        (loc (LAZY (fun _ : unit => dBytes 16))))
      (unionm (unionm (shrincs_logged_locations shrincs_prf_locations)
        (loc (R_prf_memo shrincs_khf_prf_msg q_s)))
        (loc (prf.PRF_game shrincs_khf_prf_msg q_s true)))
      (shrincs_prf_msg_real_inv q_s 0)).
    rewrite -unionmA.
    apply: (shrincs_logged_invariant _ _ _ _ _
      (shrincs_prf_msg_real_inv_invariant hedged q_s q_h bit)).
    + exact: outside_logged_link.
    + exact: outside_logged_link.
  - intros id S T arg has.
    rewrite /shrincs_logged_R_async.
    fmap_invert has.
    + rewrite !resolve_link !shrincs_logged_genE /shrincs_R_prf_msg_memo
        shrincs_R_prf_msg_async_gen shrincs_prf_resolve_gen.
      exact: (r_shrincs_prf_msg_real_gen shrincs_prf_uniform_keys
        (shrincs_prf_uniform_keys_valid emptym [interface])).
    + rewrite !resolve_link !shrincs_logged_signE /shrincs_R_prf_msg_memo
        shrincs_R_prf_msg_async_sign shrincs_prf_resolve_sign !shrincs_logged_sign_link.
      apply: r_shrincs_logged_sign (shrincs_logged_msg_real_common q_s) _.
      exact: r_shrincs_prf_msg_real_sign.
    + rewrite !resolve_link !shrincs_logged_hashE /shrincs_R_prf_msg_memo
        shrincs_R_prf_msg_async_hash shrincs_prf_resolve_hash.
      apply: r_shrincs_prf_msg_real_common.
      unfold path_rom.hash_body, path_rom.shared_lookup.
      ssprove_valid.
    + rewrite !resolve_link !shrincs_logged_forgeE !shrincs_logged_forge_link.
      apply: r_shrincs_logged_forge (shrincs_logged_msg_real_common q_s) _.
      move=> s0 s1 [hi _].
      by rewrite (hi shrincs_prf_st_loc (ltac:(fmap_solve))).
Qed.

Lemma shrincs_logged_msg_real accept hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_logged_sampledkey accept hedged q_s q_h bit)
    (shrincs_logged_R_prf_msg accept hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf_msg q_s true).
Proof.
  eapply perfect_trans; first exact: shrincs_logged_eager_perfect.
  eapply perfect_trans; last exact: shrincs_logged_lazy_perfect.
  move=> A va.
  rewrite Adv_reduction.
  exact: (shrincs_prf_msg_async_perfect _ (valid_adv_link va)).
Qed.

Lemma shrincs_logged_msg_ideal_common q_s :
  shrincs_logged_common (shrincs_prf_msg_inv q_s 0).
Proof.
  split.
  - move=> l hl s0 s1 [hi _].
    apply: hi.
    by fmap_invert hl; fmap_solve.
  - move=> l v hl.
    apply: shrincs_prf_msg_inv_put.
    by fmap_invert hl.
Qed.

Lemma shrincs_logged_msg_ideal accept hedged q_s q_h bit :
  perfect shrincs_prf_interface (shrincs_logged_post_prf accept hedged q_s q_h None bit)
    (shrincs_logged_R_prf_msg accept hedged q_s q_h bit ∘
      prf.PRF_game shrincs_khf_prf_msg q_s false).
Proof.
  rewrite /shrincs_logged_R_prf_msg.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ (shrincs_prf_msg_inv q_s 0)).
  - change (Invariant (shrincs_logged_locations shrincs_prf_locations)
      (unionm (unionm (shrincs_logged_locations shrincs_prf_locations)
        (loc (R_prf_memo shrincs_khf_prf_msg q_s)))
        (loc (prf.PRF_game shrincs_khf_prf_msg q_s false)))
      (shrincs_prf_msg_inv q_s 0)).
    rewrite -unionmA.
    apply: (shrincs_logged_invariant _ _ _ _ _
      (shrincs_prf_msg_inv_invariant hedged q_s q_h bit)).
    + exact: outside_logged.
    + exact: outside_logged_link.
  - intros id S T arg has.
    rewrite /shrincs_logged_post_prf.
    fmap_invert has.
    + rewrite !resolve_link !shrincs_logged_genE /shrincs_post_prf_game
        /shrincs_R_prf_msg_memo !shrincs_prf_resolve_gen.
      apply: r_shrincs_prf_msg_common_link.
      exact: shrincs_prf_gen_common_valid.
    + rewrite !resolve_link !shrincs_logged_signE /shrincs_post_prf_game
        /shrincs_R_prf_msg_memo !shrincs_prf_resolve_sign !shrincs_logged_sign_link.
      apply: r_shrincs_logged_sign (shrincs_logged_msg_ideal_common q_s) _.
      exact: r_shrincs_prf_msg_sign_ideal.
    + rewrite !resolve_link !shrincs_logged_hashE /shrincs_post_prf_game
        /shrincs_R_prf_msg_memo !shrincs_prf_resolve_hash.
      apply: r_shrincs_prf_msg_common_link.
      exact: shrincs_prf_hash_common_valid.
    + rewrite !resolve_link !shrincs_logged_forgeE !shrincs_logged_forge_link.
      apply: r_shrincs_logged_forge (shrincs_logged_msg_ideal_common q_s) _.
      move=> s0 s1 [hi _].
      by rewrite (hi shrincs_prf_st_loc (ltac:(fmap_solve))).
Qed.

Lemma shrincs_logged_prf_msg_advantage accept hedged q_s q_h bit (A : nom_package)
    (va : ValidPackage (loc A) shrincs_prf_interface A_export A) :
  Adv (shrincs_logged_sampledkey accept hedged q_s q_h bit)
      (shrincs_logged_post_prf accept hedged q_s q_h None bit) A =
  AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
      (A ∘ shrincs_logged_R_prf_msg accept hedged q_s q_h bit).
Proof.
  rewrite (Adv_perfect_l (shrincs_logged_msg_real accept hedged q_s q_h bit))
    (Adv_perfect_r (shrincs_logged_msg_ideal accept hedged q_s q_h bit)).
  by rewrite Adv_reduction.
Qed.
