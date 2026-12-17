(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.same

    The first two hops of the SAME bound. Each PRF is charged once on
    real-side success. The remaining probabilities are the two disjoint
    candidate paths in the shared post-PRF game, with freshness measured
    against the returned pairs and membership in the attempt log. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.suf Require Import instances.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.schedule.
From Shrincs.internal.ssprove.suf Require Import games guard.experiment
  prf_games prf_keys prf_msg prf_route.
From mathcomp Require Import reals distr.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Bound.
Context (hedged : bool) (q_s q_h : nat) (LA : Locations)
  (c : raw_code (shrincs_message × shrincs_signature))
  (vc : ValidCode LA (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c).

Lemma shrincs_logged_post_prf_reduction (accept : shrincs_freshness) :
  let A := shrincs_forger hedged LA c vc in
  AdvOf (experiment (shrincs_rom_scheme hedged) accept q_s q_h) A <=
    AdvOf (prf.PRF_game shrincs_khf_prf shrincs_prf_budget)
      (A ∘ shrincs_logged_R_prf accept hedged q_s q_h true) +
    AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
      (A ∘ shrincs_logged_R_prf_msg accept hedged q_s q_h true) +
    Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h (Some false) true) true +
    Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h (Some true) true) true.
Proof.
  cbv zeta.
  set A := shrincs_forger hedged LA c vc.
  have va : ValidPackage (loc A) shrincs_prf_interface A_export A := pack_valid A.
  have hp (G H : nom_package) :
      Pr' (A ∘ G) true <= Adv G H A + Pr' (A ∘ H) true.
  { by rewrite AdvE -lerBlDr ler_norm. }
  rewrite /A /shrincs_forger advantage_success.
  fold A.
  eapply le_trans; first exact: (hp
    (experiment (shrincs_rom_scheme hedged) accept q_s q_h true)
    (shrincs_logged_post_prf accept hedged q_s q_h None true)).
  rewrite -addrA.
  apply: lerD.
  - eapply le_trans; first exact: (Adv_triangle
      (G2 := shrincs_logged_sampledkey accept hedged q_s q_h true)).
    rewrite (shrincs_logged_prf_advantage accept hedged q_s q_h true A va)
      (shrincs_logged_prf_msg_advantage accept hedged q_s q_h true A va).
    exact: lexx.
  - have hs := shrincs_logged_canonical_split accept hedged q_s q_h LA c vc.
    cbv zeta in hs.
    by rewrite hs.
Qed.

Theorem shrincs_same_post_prf_reduction :
  let A := shrincs_forger hedged LA c vc in
  let f := same_fresh (shrincs_rom_scheme hedged) in
  AdvOf (shrincs_same_game hedged q_s q_h) A <=
    AdvOf (prf.PRF_game shrincs_khf_prf shrincs_prf_budget)
      (A ∘ shrincs_logged_R_prf f hedged q_s q_h true) +
    AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
      (A ∘ shrincs_logged_R_prf_msg f hedged q_s q_h true) +
    Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some false) true) true +
    Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some true) true) true.
Proof. exact: (shrincs_logged_post_prf_reduction (same_fresh (shrincs_rom_scheme hedged))). Qed.

Corollary shrincs_suf_post_prf_bound :
  let A := shrincs_forger hedged LA c vc in
  let f := same_fresh (shrincs_rom_scheme hedged) in
  AdvOf (shrincs_suf_game hedged q_s q_h) A <=
    shrincs_eucma_bound hedged q_s q_h LA c vc +
    (AdvOf (prf.PRF_game shrincs_khf_prf shrincs_prf_budget)
       (A ∘ shrincs_logged_R_prf f hedged q_s q_h true) +
     AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
       (A ∘ shrincs_logged_R_prf_msg f hedged q_s q_h true) +
     Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some false) true) true +
     Pr' (A ∘ shrincs_logged_post_prf f hedged q_s q_h (Some true) true) true).
Proof.
  cbv zeta.
  eapply le_trans; first exact: (shrincs_suf_bound hedged q_s q_h LA c vc).
  apply: lerD; first exact: lexx.
  exact: shrincs_same_post_prf_reduction.
Qed.

End Bound.
