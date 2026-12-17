(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.prf_games

    Lift each shared PRF experiment and reduction over a freshness
    predicate. The original package supplies GEN, SIGN and HASH verbatim.
    Record the pair only when SIGN returns a signature. FORGE reads the
    same public key, performs the original terminal checks and ROM lookup,
    then uses both logs. An optional route filters the final verdict. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.prf_memo.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  prf.schedule prf.reduction prf.message_async router.split.
From Shrincs.internal.ssprove.suf Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_freshness := freshness (shrincs_rom_scheme false).
Definition shrincs_returned_loc := returned_loc (shrincs_rom_scheme false).
Definition shrincs_logged_locations (L : Locations) :=
  unionm L [fmap shrincs_returned_loc].

Definition shrincs_logged_tail (accept : shrincs_freshness)
    (candidate : shrincs_message × shrincs_signature) (pk : bytes 48) :
    raw_code 'bool :=
  done ← get path_rom.ps_done_loc ;;
  #assert ~~ done ;;
  #put path_rom.ps_done_loc := true ;;
  attempts ← get shrincs_prf_log_loc ;;
  returned ← get shrincs_returned_loc ;;
  if fxmss_sf_message_valid candidate.1 then
    md ← path_rom.optional_lookup (shrincs_rom_scheme false)
      (fxmss_sf_verify_query pk candidate.1 candidate.2) ;;
    ret (shrincs_verify_finish pk candidate.1 candidate.2 md &&
      accept attempts returned candidate)
  else ret false.

Definition shrincs_logged_check (accept : shrincs_freshness) candidate :
    raw_code 'bool :=
  st ← getSome shrincs_prf_st_loc ;;
  shrincs_logged_tail accept candidate st.2.2.1.

Definition shrincs_logged_forge (accept : shrincs_freshness)
    (route : option bool) (bit : bool) candidate : raw_code 'bool :=
  verdict ← shrincs_logged_check accept candidate ;;
  ret (if route is Some b then
    bit && verdict && (shrincs_stateless_route candidate.2 == b)
  else bit && verdict).

Lemma shrincs_logged_forge_valid accept route bit candidate :
  ValidCode (shrincs_logged_locations shrincs_prf_locations) [interface]
    (shrincs_logged_forge accept route bit candidate).
Proof.
  rewrite /shrincs_logged_forge /shrincs_logged_check /shrincs_logged_tail
    /path_rom.optional_lookup /path_rom.shared_lookup.
  ssprove_valid.
Qed.

Lemma shrincs_record_return_valid cm answer :
  ValidCode (shrincs_logged_locations shrincs_prf_locations) [interface]
    (record_return (shrincs_rom_scheme false) cm answer).
Proof. rewrite /record_return; ssprove_valid. Qed.

Section Lift.
Context (I : Interface) (P : package I shrincs_prf_interface)
  (hl : fsubmap (shrincs_logged_locations shrincs_prf_locations)
    (shrincs_logged_locations (loc P))).

Local Lemma prefix_valid o x :
  fhas shrincs_prf_interface o ->
  ValidCode (shrincs_logged_locations (loc P)) I (resolve P o x).
Proof.
  move=> ho.
  apply: valid_injectLocations (fsubmapUl _ _) _.
  exact: valid_resolve (pack_valid P) ho.
Qed.

Definition shrincs_logged_prf (accept : shrincs_freshness)
    (route : option bool) (bit : bool) : package I shrincs_prf_interface.
Proof.
  notypeclasses refine [package shrincs_logged_locations (loc P);
    [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
      resolve P (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp };
    [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
      answer ← resolve P (mkopsig path_rom.SIGN (shrincs_message × 'bool)
        ('option shrincs_signature)) q ;;
      record_return (shrincs_rom_scheme false) q.1 answer };
    [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
      resolve P (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x };
    [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
      shrincs_logged_forge accept route bit c }
  ].
  repeat eapply valid_package_cons.
  - exact: valid_empty_package.
  - move=> c.
    apply: valid_injectLocations hl _.
    apply: valid_injectMap (fsub0map _) _.
    exact: shrincs_logged_forge_valid.
  - move=> x.
    apply: (prefix_valid (mkopsig path_rom.HASH fxmss_sf_hash_input
      ('option (bytes 32))) x).
    fmap_solve.
  - move=> q.
    apply: valid_bind.
    + apply: (prefix_valid (mkopsig path_rom.SIGN (shrincs_message × 'bool)
        ('option shrincs_signature)) q).
      fmap_solve.
    + move=> answer.
      apply: valid_injectLocations hl _.
      apply: valid_injectMap (fsub0map _) _.
      exact: shrincs_record_return_valid.
  - move=> sp.
    apply: (prefix_valid (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp).
    fmap_solve.
Defined.

Lemma shrincs_logged_genE accept route bit sp :
  resolve (shrincs_logged_prf accept route bit)
    (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp =
  resolve P (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp.
Proof. by rewrite /shrincs_logged_prf /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_logged_signE accept route bit q :
  resolve (shrincs_logged_prf accept route bit)
    (mkopsig path_rom.SIGN (shrincs_message × 'bool) ('option shrincs_signature)) q =
  (answer ← resolve P (mkopsig path_rom.SIGN (shrincs_message × 'bool)
      ('option shrincs_signature)) q ;;
   record_return (shrincs_rom_scheme false) q.1 answer).
Proof. by rewrite /shrincs_logged_prf /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_logged_hashE accept route bit x :
  resolve (shrincs_logged_prf accept route bit)
    (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x =
  resolve P (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x.
Proof. by rewrite /shrincs_logged_prf /resolve /= coerce_kleisliE. Qed.

Lemma shrincs_logged_forgeE accept route bit candidate :
  resolve (shrincs_logged_prf accept route bit)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  shrincs_logged_forge accept route bit candidate.
Proof. by rewrite /shrincs_logged_prf /resolve /= coerce_kleisliE. Qed.

End Lift.

(** The keyed model and its uniform-table hybrid keep the EU key and
    message-randomizer choices. Only the return log and checker change. *)
Definition shrincs_logged_keyed accept hedged q_s q_h bit :=
  shrincs_logged_prf _ (shrincs_keyed_game hedged q_s q_h bit)
    (fsubmapxx _) accept None bit.

Definition shrincs_logged_sampledkey accept hedged q_s q_h bit :=
  shrincs_logged_prf _ (shrincs_sampledkey_game hedged q_s q_h bit)
    (fsubmapxx _) accept None bit.

(** Both paths share the EU post-PRF tables. Filtering by the candidate
    indicator leaves all prefix calls and the terminal lookup unchanged. *)
Definition shrincs_logged_post_prf accept hedged q_s q_h route bit :=
  shrincs_logged_prf _ (shrincs_post_prf_game hedged q_s q_h bit)
    (fsubmapxx _) accept route bit.

(** The reductions add the same logging and checker to the EU memoizing
    clients. Neither operation makes an extra PRF request. *)
Definition shrincs_logged_R_prf accept hedged q_s q_h bit : nom_package :=
  shrincs_logged_prf _ (shrincs_R_prf_memo hedged q_s q_h bit)
    (fsubmapxx _) accept None bit ∘
  R_prf_memo shrincs_khf_prf shrincs_prf_budget.

Definition shrincs_logged_R_prf_msg accept hedged q_s q_h bit : nom_package :=
  shrincs_logged_prf _ (shrincs_R_prf_msg_memo hedged q_s q_h bit)
    (fsubmapxx _) accept None bit ∘
  R_prf_memo shrincs_khf_prf_msg q_s.

Lemma shrincs_logged_async_sub :
  fsubmap (shrincs_logged_locations shrincs_prf_locations)
    (shrincs_logged_locations shrincs_prf_msg_async_locations).
Proof.
  rewrite -fhas_fsubmap /shrincs_logged_locations /shrincs_prf_msg_async_locations
    /shrincs_prf_locations.
  move=> kv hk.
  fmap_invert hk; reflexivity.
Qed.

(** The EU asynchronous client still primes the key during GEN and
    retrieves it at first use. Both schedules observe the same returns. *)
Definition shrincs_logged_R_async accept hedged q_s q_h bit :=
  shrincs_logged_prf _ (shrincs_R_prf_msg_async hedged q_s q_h bit)
    shrincs_logged_async_sub accept None bit.
