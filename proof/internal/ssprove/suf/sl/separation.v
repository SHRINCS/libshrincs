(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.separation

    Rename only the original forger. Its new locations are separate
    from the router, the cover game, the FORS simulation and OpenPRE.
    The router's return log keeps its name throughout. *)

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

From Shrincs.internal.ssprove.lib Require Import games.open_pre.
From Shrincs.internal.ssprove.slh Require Import fors.sim.
From Shrincs.internal.ssprove.suf.sl Require Import router canonical history candidate.
From extructures Require Import fperm.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.


Definition shrincs_sl_pi (L : Locations) : {fperm atom} :=
  fresh (((shrincs_sl_locs : Locations), slh_cover_locations), (sim_locations, (open_pre.locations sim_T : Locations))) L.

Definition shrincs_sl_private (L : Locations) : Locations := shrincs_sl_pi L ∙ L.

Lemma shrincs_sl_private_sep L :
  [/\ fseparate (shrincs_sl_private L) shrincs_sl_locs,
      fseparate (shrincs_sl_private L) slh_cover_locations,
      fseparate (shrincs_sl_private L) sim_locations &
      fseparate (shrincs_sl_private L) (open_pre.locations sim_T)].
Proof.
  have hd : disj (((shrincs_sl_locs : Locations), slh_cover_locations),
      (sim_locations, (open_pre.locations sim_T : Locations))) (shrincs_sl_private L) :=
    fresh_disjoint.
  rewrite /disj !supp_prod !fdisjointUl in hd.
  case/andP: hd => /andP [hr hc] /andP [hs ho].
  by split; rewrite fseparate_disj /disj fdisjoint_sym.
Qed.

Lemma shrincs_sl_private_outside L l :
  fhas (shrincs_sl_private L) l -> shrincs_sl_outside l.
Proof.
  move=> hl.
  have [hr hc _ _] := shrincs_sl_private_sep L.
  have h1 := notin_has_separate _ _ _ hl hr.
  have h2 := notin_has_separate _ _ _ hl hc.
  rewrite /shrincs_sl_locs /shrincs_logged_locations domm_union in_fsetU
    !domm_mkfmap !inE /= !negb_or in h1.
  rewrite /slh_cover_locations domm_union in_fsetU
    !domm_mkfmap !inE /= !negb_or in h2.
  case/andP: h1 => /andP [ha _] hb.
  case/andP: h2 => /andP [hk _] /andP [hi _].
  by split.
Qed.

Lemma shrincs_sl_router_disjoint :
  [/\ fseparate shrincs_sl_locs slh_cover_locations,
      fseparate shrincs_sl_locs sim_locations &
      fseparate shrincs_sl_locs (open_pre.locations sim_T)].
Proof.
  have hd : fseparate shrincs_sl_locs
      (unionm slh_cover_locations (unionm sim_locations (open_pre.locations sim_T))).
  { constructor. apply/fdisjointP => x.
    rewrite /shrincs_sl_locs /shrincs_logged_locations /slh_cover_locations
      !domm_union !in_fsetU !domm_mkfmap.
    cbn [map].
    rewrite !inE.
    move=> /orP [hx|/eqP ->] //.
    do 6 (case/orP: hx => [/eqP ->|hx] //).
    by move/eqP: hx => ->. }
  case: hd => hd.
  rewrite (domm_union slh_cover_locations _) (domm_union sim_locations _)
    !fdisjointUr in hd.
  case/andP: hd => hc /andP [hs ho].
  split; constructor; assumption.
Qed.

Definition shrincs_sl_locations L := unionm (shrincs_sl_private L) shrincs_sl_locs.

Lemma shrincs_sl_separate L :
  [/\ fseparate (shrincs_sl_locations L) slh_cover_locations,
      fseparate (shrincs_sl_locations L) sim_locations &
      fseparate (shrincs_sl_locations L) (open_pre.locations sim_T)].
Proof.
  have [_ hc hs ho] := shrincs_sl_private_sep L.
  have [hc' hs' ho'] := shrincs_sl_router_disjoint.
  split; apply: fseparateUl; assumption.
Qed.

Lemma shrincs_sl_router_valid hedged q_s q_h o x :
  fhas (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) o ->
  ValidCode shrincs_sl_locs slh_prefix
    (resolve (shrincs_sl_router hedged q_s q_h) o x).
Proof.
  move=> ho.
  rewrite /shrincs_sl_router shrincs_sl_resolve_prefix; first exact ho.
  exact: shrincs_sl_prefix_valid ho.
Qed.

Lemma shrincs_sl_router_sep L : fseparate (shrincs_sl_private L) shrincs_sl_locs.
Proof. by have [hd _ _ _] := shrincs_sl_private_sep L. Qed.

Section Renaming.
Context (hedged : bool) (q_s q_h : nat) (L : Locations)
  (c : raw_code (shrincs_message × shrincs_signature))
  (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c).

Definition shrincs_sl_body := shrincs_sl_routed hedged q_s q_h (shrincs_sl_pi L ∙ c).

Lemma shrincs_sl_body_valid :
  ValidCode (shrincs_sl_locations L) slh_prefix shrincs_sl_body.
Proof.
  exact (shrincs_sl_code_valid hedged _ _ (mcode_valid (f := shrincs_sl_pi L) vc)
    (shrincs_sl_router hedged q_s q_h)
    (shrincs_sl_candidate (same_fresh (shrincs_rom_scheme hedged)))
    (shrincs_sl_router_valid hedged q_s q_h) (shrincs_sl_candidate_valid _) (shrincs_sl_router_sep L)).
Defined.

Lemma shrincs_sl_alpha :
  (shrincs_forger hedged L c vc ∘ shrincs_sl_router hedged q_s q_h)%sep ≡
  (slh_canonical_forger _ _ shrincs_sl_body_valid : nom_package).
Proof.
  pose proof (shrincs_sl_router_sep L) as hd.
  have he : disj (shrincs_sl_pi L ∙ (shrincs_forger hedged L c vc : nom_package))
      (shrincs_sl_router hedged q_s q_h : nom_package).
  { rewrite -fseparate_disj. exact hd. }
  rewrite -(@rename_alpha _ (shrincs_forger hedged L c vc : nom_package) (shrincs_sl_pi L)).
  rewrite -(share_link_sep_link he) shrincs_sl_forger_rename.
  have hc := shrincs_sl_canonical hedged _ _ (mcode_valid (f := shrincs_sl_pi L) vc)
    (shrincs_sl_router hedged q_s q_h)
    (shrincs_sl_candidate (same_fresh (shrincs_rom_scheme hedged)))
    (shrincs_sl_router_valid hedged q_s q_h) (shrincs_sl_candidate_valid _) (shrincs_sl_router_sep L)
    (shrincs_sl_resolve_forge _ _ _ _).
  rewrite hc. reflexivity.
Qed.

End Renaming.
