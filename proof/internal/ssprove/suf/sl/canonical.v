(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.canonical

    Canonical form for a router that makes one terminal call. Choose
    disjoint adversary locations up front so the router and the return
    log retain their original location names throughout the simulation. *)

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

From Shrincs.internal.ssprove.suf.sl Require Import router.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.


Section Canonical.

Context (hedged : bool) (L : Locations)
  (c : raw_code (shrincs_message × shrincs_signature))
  (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c).

Lemma shrincs_sl_forger_rename pi :
  pi ∙ (shrincs_forger hedged L c vc : nom_package) =
  (shrincs_forger hedged (pi ∙ L) (pi ∙ c) (mcode_valid (f := pi) vc) : nom_package).
Proof.
  apply: eq_nom_package; first by [].
  rewrite /= /rename /=.
  apply/eq_fmap => k.
  rewrite mapmE !setmE.
  case: (k == 0) => //=.
  rewrite /rename /=.
  congr (Some _).
  congr (mkdef _ _ _).
  apply: functional_extensionality => u.
  exact: terminal_measure_rename.
Qed.

Context (R : package slh_interface shrincs_prf_interface)
  (d : shrincs_message × shrincs_signature -> raw_code (slh_message × slh_signature))
  (vp : forall o a, fhas (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) o ->
    ValidCode (loc R) slh_prefix (resolve R o a))
  (vd : forall cand, ValidCode (loc R) slh_prefix (d cand))
  (sep : fseparate L (loc R)).

Definition shrincs_sl_code : raw_code (slh_message × slh_signature) :=
  cand ← code_link c R ;; d cand.

Lemma shrincs_sl_code_valid :
  ValidCode (unionm L (loc R)) slh_prefix shrincs_sl_code.
Proof.
  have hsub := fsubmapUr _ _ (fseparate_compat _ _ sep).
  apply: valid_bind.
  - apply: (valid_code_link_pt _ _
      (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged))).
    + exact: valid_injectLocations (fsubmapUl _ _) vc.
    + move=> o a ho. exact: valid_injectLocations hsub (vp o a ho).
  - move=> cand. exact: valid_injectLocations hsub (vd cand).
Qed.

Lemma shrincs_sl_canonical
    (terminal : forall cand, resolve R
      (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) cand =
      slh_measure (d cand)) :
  share_link (shrincs_forger hedged L c vc) R =
  (slh_canonical_forger _ _ shrincs_sl_code_valid : nom_package).
Proof.
  have he : code_link (path_rom.measure (shrincs_rom_scheme hedged) c) R =
      slh_measure shrincs_sl_code.
  { rewrite /path_rom.measure /shrincs_sl_code /slh_measure code_link_bind bind_assoc.
    apply: bind_cong; first reflexivity.
    apply: boolp.funext => cand.
    cbn [code_link].
    by rewrite bind_ret terminal. }
  apply: eq_nom_package; first by [].
  apply/eq_fmap => o.
  rewrite /= /link mapmE !setmE emptymE.
  case: (o == 0) => //=.
  by rewrite -he.
Qed.

End Canonical.
