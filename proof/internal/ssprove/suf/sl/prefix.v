(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.prefix

    The provenance invariant through a full forger prefix. Both branches
    of the router remain available on every signing call. *)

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

From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.suf.sl Require Import router terminal provenance ladder history.
From Shrincs.internal.ssprove.shrincs Require Import prf.message.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.


Lemma shrincs_sl_assert_fail (A B : choice_type)
    (c : false = true -> raw_code A) (f : A -> raw_code B) h out :
  out \in dinsupp (Pr_code (bind (assertD false c) f) h) -> False.
Proof.
  rewrite Pr_code_bind => /dinsupp_dlet [v].
  by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
Qed.

Lemma shrincs_sl_history_sign hedged q_s request (G : raw_package)
    (he : forall m, resolve G
      (mkopsig slh_SIGN slh_message ('option slh_signature)) m =
      slh_sign_with (slh_cover_fresh q_s) hedged q_s m) :
  preserves_state shrincs_sl_history
    (ans ← code_link (shrincs_stateless_sign_body hedged q_s request)
      G ;;
     record_return (shrincs_rom_scheme false) request.1 ans).
Proof.
  case: request => cm [|]; last first.
  { rewrite /shrincs_stateless_sign_body.
    cbn [fst snd].
    have hv : ValidCode shrincs_prf_locations [interface]
        (shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s (cm, false)).
    { rewrite /shrincs_prf_sign_body /shrincs_prf_randomizer /path_rom.shared_lookup.
      ssprove_valid. }
    rewrite (code_link_scheme _ _ _ _ hv).
    apply: preserves_state_bind; first exact: shrincs_sl_history_sf.
    exact: shrincs_sl_history_record. }
  move=> h hh out.
  rewrite /shrincs_stateless_sign_body.
  cbn [fst snd bind code_link].
  rewrite Pr_code_get.
  case hs: (get_heap h shrincs_prf_st_loc) => [st|]; fold @code_link;
    rewrite code_link_assertD; last by
      fold @bind; move=> hp; exfalso; exact: shrincs_sl_assert_fail hp.
  cbn [bind assertD code_link].
  rewrite Pr_code_get.
  case: (get_heap h path_rom.ps_done_loc); fold @code_link;
    rewrite code_link_assertD; first by
      fold @bind; move=> hp; exfalso; exact: shrincs_sl_assert_fail hp.
  cbn [bind assertD code_link].
  rewrite Pr_code_get.
  case: (get_heap h path_rom.ps_scnt_loc < q_s); fold @code_link;
    rewrite code_link_assertD; last by
      fold @bind; move=> hp; exfalso; exact: shrincs_sl_assert_fail hp.
  cbn [bind assertD code_link].
  rewrite Pr_code_put Pr_code_get Pr_code_put.
  have hp := shrincs_sl_history_put _ shrincs_prf_log_loc
    (cm :: get_heap (set_heap h path_rom.ps_scnt_loc
      (get_heap h path_rom.ps_scnt_loc).+1) shrincs_prf_log_loc)
    (ltac:(by split)) (shrincs_sl_history_put h path_rom.ps_scnt_loc
      (get_heap h path_rom.ps_scnt_loc).+1 (ltac:(by split)) hh).
  case: (fxmss_sf_message_valid cm); last by rewrite Pr_code_ret => /in_dunit ->.
  cbn [code_link getSome].
  rewrite he. fold @bind. rewrite bind_assoc.
  apply: (shrincs_sl_record_component _ st hedged q_s cm _ hp).
  by rewrite !get_set_heap_neq.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Provenance after any linked prefix *)

Lemma shrincs_sl_history_prefix hedged q_s q_h L
    (c : raw_code (shrincs_message × shrincs_signature))
    (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c)
    (ho : forall l : Location, fhas L l -> shrincs_sl_outside l) accept :
  preserves_state shrincs_sl_history
    (code_link c (link (shrincs_R_logged_stateless accept hedged q_s q_h)
      (slh_strong_cover hedged q_s))).
Proof.
  apply: preserves_state_link vc _ _.
  - move=> l v hl h. exact: shrincs_sl_history_put (ho l hl).
  - move=> o ha x.
    rewrite resolve_link shrincs_sl_resolve_prefix; first exact ha.
    rewrite /shrincs_sl_prefix.
    fmap_invert ha.
    + rewrite shrincs_logged_genE.
      have he : resolve (shrincs_R_stateless hedged q_s q_h)
          (mkopsig path_rom.GEN shrincs_setup (bytes 48)) x =
          shrincs_stateless_gen_body x.
      { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
      rewrite he. exact: shrincs_sl_history_gen.
    + rewrite shrincs_logged_signE shrincs_logged_sign_link.
      have he : resolve (shrincs_R_stateless hedged q_s q_h)
          (mkopsig path_rom.SIGN (shrincs_message × 'bool)
            ('option shrincs_signature)) x = shrincs_stateless_sign_body hedged q_s x.
      { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
      rewrite he. apply: shrincs_sl_history_sign => m.
      by rewrite /slh_strong_cover /slh_cover_game /resolve /= coerce_kleisliE.
    + rewrite shrincs_logged_hashE.
      have he : resolve (shrincs_R_stateless hedged q_s q_h)
          (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x =
          path_rom.hash_body (shrincs_rom_scheme false) q_h x.
      { by rewrite /shrincs_R_stateless /resolve /= coerce_kleisliE. }
      have hv : ValidCode
          [fmap path_rom.ps_done_loc; path_rom.ps_hcnt_loc; shrincs_prf_rom_loc]
          [interface] (path_rom.hash_body (shrincs_rom_scheme false) q_h x).
      { rewrite /path_rom.hash_body /path_rom.shared_lookup. ssprove_valid. }
      rewrite he (code_link_scheme _ _ _ _ hv).
      apply: shrincs_sl_frame hv.
      move=> l hl. by fmap_invert hl; split.
Qed.
