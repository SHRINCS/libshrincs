(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_repro

    The reprogramming hop for any predicate of the final message,
    signature and signing log. The simulator still makes at most one
    terminal query, irrespective of how freshness is tested. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude toolkit.ro_plus toolkit.reprogram_sep toolkit.relational_rules.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games bound.reprogramming repro.games repro.invariant repro.sign
  instance repro.hop.
From Shrincs.internal.ssprove.suf Require Import sf_games.
From Stdlib Require Import BinInt.
From mathcomp Require Import reals.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_R_reprogram P Q fresh :=
  sf_service _ (R_reprogram P Q true)
    (sf_check P fresh false sf_all repro_query)
    (fun cm sg => sf_check_valid P fresh false sf_all _ _ cm sg repro_query_valid).

Local Opaque shrincs_fxmss_lookup repro_query.

Lemma sf_repro_forge_couple P Q fresh filter keep c cm sg :
  ⊢ ⦃ fun '(h0, h1) => repro_inv Q (h0, h1) ⦄
    sf_check P fresh filter keep (shrincs_fxmss_lookup P) cm sg ≈
    code_link (sf_check P fresh filter keep repro_query cm sg)
      (RO_repro_sep (bytes 16) repro_suffix (bytes 32) shrincs_fxmss_coord
        repro_separator (shrincs_fxmss_secret_dist P) (shrincs_fxmss_digest_dist P)
          (repro_query_budget Q) c)
  ⦃ fun '(v0, h0) '(v1, h1) => v0 = v1 /\ repro_inv Q (h0, h1) ⦄.
Proof.
  rewrite /sf_check.
  ssprove_code_simpl.
  simpl.
  rewrite /repro_inv.
  ssprove_sync => sto.
  case: sto => [st|] /=.
  2: {
    exact: r_fail.
  }
  eapply r_get_remember_lhs => done.
  eapply (r_get_rhs_known shrincs_fxmss_done_loc done).
  {
    move=> s0 s1 [[hi hr] hd].
    by rewrite -(hi shrincs_fxmss_done_loc (ltac:(fmap_solve))); exact: hd.
  }
  ssprove_code_simpl.
  simpl.
  ssprove_sync => hdone.
  have hd : done = false by case: done hdone.
  eapply r_put_lhs.
  eapply r_put_rhs.
  eapply rpre_weaken_rule with
  (pre := fun '(h0, h1) => repro_query_inv Q (h0, h1)).
  2: {
    move=> s0 s1 [s1a [[s0a [hpre ->]] ->]].
    case: hpre => [[hi [hmap hcons hquota]] hdone0].
    rewrite /rem_inv /get_side /= in hdone0.
    rewrite /get_side /= in hmap hcons hquota.
    rewrite hdone0 hd /= in hquota.
    split.
    - split.
      + apply: put_pre_cond_heap_ignore.
        exact: hi.
      + rewrite /rel_app /get_side /=.
        split;
        repeat first
          [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
        * exact: hmap.
        * exact: hcons.
        * have h := repro_quota_forge Q _ _ _ _ false hquota (erefl : (0 < 1) = true).
          by rewrite addn0 in h.
    - rewrite /repro_query_ready.
      repeat first
        [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
      split.
      + exact: repro_query_capacity_forge hquota (erefl : (0 < 1) = true).
      + rewrite addn1 ltnS.
        case: hquota => _ _ _ hq.
        by rewrite addn0 in hq.
  }
  rewrite /repro_query_inv /repro_inv.
  ssprove_sync => lg.
  ssprove_sync => kt.
  ssprove_sync => sd.
  ssprove_sync => rt.
  ssprove_code_simpl.
  simpl.
  case: (shrincs_fxmss_message_valid cm).
  2: {
    apply r_ret => h0 h1 [hinv hr].
    by split.
  }
  case: (shrincs_sf_parse sg) => [[[[a r] i] fsig]|].
  2: {
    apply r_ret => h0 h1 [hinv hr].
    by split.
  }
  rewrite ?code_link_bind.
  eapply r_bind with (mid := fun '(v0, h0) '(v1, h1) => v0 = v1 /\ repro_inv Q (h0, h1)).
  - exact: repro_lookup_couple.
  - move=> md0 md1.
    apply r_ret => h0 h1 [-> hinv].
    by split.
Qed.

Local Opaque repro_gen_body repro_sign_body repro_hash_body.

Lemma sf_repro_eq P Q fresh (ideal : bool) :
  perfect I_forge
    (if ideal then sf_reprogrammed P Q fresh else sf_randomized P Q fresh)
    (sf_R_reprogram P Q fresh ∘
      RO_repro_sep (bytes 16) repro_suffix (bytes 32) shrincs_fxmss_coord
        repro_separator (shrincs_fxmss_secret_dist P) (shrincs_fxmss_digest_dist P)
          (repro_query_budget Q) ideal).
Proof.
  ssprove_share.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ (repro_inv Q)).
  { by case: ideal; exact: (repro_inv_invariant P Q true). }
  move=> id S T arg has.
  rewrite resolve_link /sf_R_reprogram.
  fmap_invert has.
  - case: ideal; rewrite /sf_reprogrammed /sf_randomized !sf_genE; simplify_linking;
      rewrite (code_link_scheme shrincs_fxmss_locs _ _ _ (repro_gen_valid P _ arg));
      exact (repro_gen_couple P Q arg).
  - case: ideal; rewrite /sf_reprogrammed /sf_randomized !sf_signE.
    + simplify_linking. exact: repro_sign_ideal.
    + simplify_linking.
      have h := repro_sign_real P Q true arg.
      rewrite /G_forge_randomized /G_forge /resolve /= coerce_kleisliE in h.
      exact: h.
  - case: ideal; rewrite /sf_reprogrammed /sf_randomized !sf_hashE; simplify_linking.
    + exact (repro_hash_couple P Q true arg).
    + cbv beta delta [repro_hash_body].
      exact (repro_hash_couple P Q false arg).
  - case: arg => cm sg.
    case: ideal; rewrite /sf_reprogrammed /sf_randomized !sf_forgeE;
      exact: sf_repro_forge_couple.
Qed.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Lemma sf_repro_bound Q fresh (A : adversary I_forge) :
  Adv (sf_randomized shrincs_fxmss_sha256 Q fresh)
    (sf_reprogrammed shrincs_fxmss_sha256 Q fresh) A <=
  (shrincs_fxmss_hash_budget Q + shrincs_fxmss_sign_budget Q + 1)%:R /
    ((2 ^ 128)%nat)%:R.
Proof.
  rewrite (Adv_perfect_l (sf_repro_eq shrincs_fxmss_sha256 Q fresh false))
    (Adv_perfect_r (sf_repro_eq shrincs_fxmss_sha256 Q fresh true)).
  rewrite Adv_reduction Adv_sym.
  apply: repro_sep_sha256_bound.
Qed.
