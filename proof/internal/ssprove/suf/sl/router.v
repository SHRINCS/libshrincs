(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sl.router

    The signed-message restriction of the EU router is replaced by a
    predicate on attempts and successful returns. The SLH endpoint checks
    validity and the filter alone. The router runs the full terminal
    lookup and sends the empty signature on refusal. *)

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

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_repeat_accept (K : slh_filter) : slh_acc_fn :=
  fun st _ c => slh_accept K st [::] c.

Definition shrincs_sl_candidate (accept : shrincs_freshness)
    (c : shrincs_message × shrincs_signature) :
    raw_code (slh_message × slh_signature) :=
  st ← getSome shrincs_prf_st_loc ;;
  verdict ← shrincs_logged_tail accept c st.2.2.1 ;;
  ret (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) c.1,
    if verdict && shrincs_stateless_route c.2 then behead c.2 else [::]).

Definition shrincs_sl_locs := shrincs_logged_locations shrincs_prf_locations.

Lemma shrincs_sl_candidate_valid accept c :
  ValidCode shrincs_sl_locs slh_prefix (shrincs_sl_candidate accept c).
Proof.
  unfold shrincs_sl_candidate, shrincs_logged_tail, path_rom.optional_lookup,
    path_rom.shared_lookup.
  ssprove_valid.
Qed.

Definition shrincs_sl_prefix hedged q_s q_h :=
  shrincs_logged_prf _ (shrincs_R_stateless hedged q_s q_h) (fsubmapxx _)
    (same_fresh (shrincs_rom_scheme false)) None true.

Lemma shrincs_sl_prefix_valid hedged q_s q_h o x :
  fhas (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false)) o ->
  ValidCode shrincs_sl_locs slh_prefix
    (resolve (shrincs_sl_prefix hedged q_s q_h) o x).
Proof.
  move=> ho.
  have hv := slh_stateless_prefix_valid hedged q_s q_h o ho x.
  have hw := valid_injectLocations _ _ _ _ (fsubmapUl _ [fmap shrincs_returned_loc]) hv.
  rewrite /shrincs_sl_prefix.
  fmap_invert ho.
  - by rewrite shrincs_logged_genE.
  - rewrite shrincs_logged_signE.
    apply: valid_bind hw _ => ans.
    apply: valid_injectMap (fsub0map _) _.
    exact: shrincs_record_return_valid.
  - by rewrite shrincs_logged_hashE.
Qed.

(** The EU GEN, SIGN and HASH handlers, with [record_return] around SIGN.
    Only FORGE calls CHECK, so the routed prefix has the SLH prefix type. *)
Definition shrincs_R_logged_stateless (accept : shrincs_freshness)
    (hedged : bool) (q_s q_h : nat) : package slh_interface shrincs_prf_interface.
Proof.
  pose P := shrincs_sl_prefix hedged q_s q_h.
  notypeclasses refine [package shrincs_sl_locs;
    [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
      resolve P (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp };
    [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
      resolve P (mkopsig path_rom.SIGN (shrincs_message × 'bool)
        ('option shrincs_signature)) q };
    [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
      resolve P (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x };
    [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
      slh_measure (shrincs_sl_candidate accept c) }
  ].
  repeat eapply valid_package_cons.
  - exact: valid_empty_package.
  - move=> c.
    apply: valid_bind.
    + exact: valid_injectMap _ slh_prefix_sub (shrincs_sl_candidate_valid accept c).
    + move=> candidate.
      apply: valid_opr => [|v]; first by fmap_solve.
      exact: valid_ret.
  - move=> x.
    apply: (valid_resolve _ _ _ _ (mkopsig path_rom.HASH fxmss_sf_hash_input
      ('option (bytes 32))) x (pack_valid P)).
    fmap_solve.
  - move=> x.
    apply: (valid_resolve _ _ _ _ (mkopsig path_rom.SIGN
      (shrincs_message × 'bool) ('option shrincs_signature)) x (pack_valid P)).
    fmap_solve.
  - move=> x.
    apply: (valid_resolve _ _ _ _ (mkopsig path_rom.GEN shrincs_setup (bytes 48))
      x (pack_valid P)).
    fmap_solve.
Defined.

Lemma shrincs_sl_resolve_prefix accept hedged q_s q_h o x :
  fhas (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false)) o ->
  resolve (shrincs_R_logged_stateless accept hedged q_s q_h) o x =
    resolve (shrincs_sl_prefix hedged q_s q_h) o x.
Proof.
  move=> ho.
  by fmap_invert ho; rewrite /shrincs_R_logged_stateless /resolve /= coerce_kleisliE.
Qed.

Lemma shrincs_sl_resolve_forge accept hedged q_s q_h c :
  resolve (shrincs_R_logged_stateless accept hedged q_s q_h)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) c =
  slh_measure (shrincs_sl_candidate accept c).
Proof. by rewrite /shrincs_R_logged_stateless /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_sl_prefix_link hedged q_s q_h o x acc :
  fhas (path_rom.I_EUCMA_prefix (shrincs_rom_scheme false)) o ->
  code_link (resolve (shrincs_sl_prefix hedged q_s q_h) o x)
    (slh_acc_game acc hedged q_s) =
  code_link (resolve (shrincs_sl_prefix hedged q_s q_h) o x)
    (slh_ideal_eucma_game hedged q_s true).
Proof.
  move=> ho.
  apply: code_link_resolve_eq (shrincs_sl_prefix_valid _ _ _ _ _ ho) _.
  move=> op hop y.
  by fmap_invert hop; rewrite /slh_acc_game /slh_ideal_eucma_game /resolve /=
    !coerce_kleisliE.
Qed.
