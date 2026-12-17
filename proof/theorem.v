(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 *)

From Shrincs Require Import contracts.
From Shrincs Require Import games schemes.
From Shrincs.internal.vst.support Require Import base.
From Shrincs.internal.vst Require Import link.
From Shrincs.internal.vst.sha256 Require Import correct vsu.
From Shrincs.internal.ssprove.wots Require Import instance security.
From Shrincs.internal.ssprove.wots Require Import
  hop.prf hop.ud hop.grind hop.compress hop.chain_tcr hop.chain_pre.
From Shrincs.internal.ssprove.fxmss Require Import theorem.
From Shrincs.internal.ssprove.slh Require Import model.correct.
From Shrincs.internal.ssprove.shrincs Require Import prf.reduction theorem.
From Shrincs.internal.ssprove.suf Require Import theorem.
From Shrincs.internal.ssprove.suf.grind Require security.
From Shrincs.internal.ssprove.rom Require Import
  smtcr_instances smpre_instances smud_instances prf_instances tcrx_instances
  dspr_instances itsr_parser itsr_numeric itsr_security itsr_concrete_pull
  grind_instances.
From VST.floyd Require Import VSU.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import List.
From mathcomp Require Import boot order reals.
From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec.

Module Scheme := Shrincs.schemes.
Module Hash := Shrincs.contracts.
Module HashProof := Shrincs.internal.vst.sha256.correct.
Module FullProof := Shrincs.internal.ssprove.slh.model.correct.

Import ListNotations.
Import PackageNotation.
Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.
Close Scope package_scope.
Close Scope sep_scope.

Theorem shrincs_correct_and_secure :
  (forall (message_digest : Bytes 32) (sk_seed pk_seed : Bytes 16)
          (node_height : UInt8) (node_index : UInt64)
          (tree_balanced : bool) (tree_depth : UInt8)
          (signature : Bytes (2 + WOTS_C_CHAINS_SIZE)%N),
     wots_c_sign message_digest sk_seed pk_seed node_height node_index tree_balanced tree_depth
       = Some signature ->
     wots_c_pubkey_from_sig signature message_digest pk_seed node_height node_index
       = Some (wots_c_pubkey_gen sk_seed pk_seed node_height node_index
                 tree_balanced tree_depth))
  /\
  (@VSU NullExtension.Espec nil nil shrincs_QP
     ([ contracts.shrincs_wots_c_pubkey_gen_spec;
        contracts.shrincs_wots_c_sign_spec;
        contracts.shrincs_wots_c_pubkey_from_sig_spec ]) emp)
  /\
  (forall (node_height : UInt8) (node_index : UInt64)
          (tree_balanced : bool) (tree_depth : UInt8)
          (A : nom_package),
     ValidPackage (loc A)
       (I_KOTS (Scheme.wots_c_scheme node_height node_index tree_balanced tree_depth))
       A_export A ->
     let P := wc_sha256 node_height node_index tree_balanced tree_depth in
     AdvOf (Scheme.wots_c_kots_game node_height node_index tree_balanced tree_depth) A
     <= AdvOf (PRF_game shrincs_khf_prf wots_c_chain_count)
          (A ∘ R_prf P (bytes 16) shrincs_prf (dBytes 16) true)%sep
      + \sum_(0 <= s < wots_c_w.-2)
          AdvOf (SMUD_game shrincs_thf wots_c_hash_class wots_c_chain_count)
            (A ∘ R_ud P true s)%sep
      + AdvOf (STCRP_game shrincs_thf wots_c_grind_class (bytes 32)
                 wots_c_grind_enc wots_c_grind_prp wots_c_counter_max 1)
          (A ∘ R_grind P)%sep
      + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class 1)
          (A ∘ R_compress P)%sep
      + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
                 (tcr_budget wots_c_chain_count wots_c_w))
          (A ∘ R_chain_tcr P)%sep
      + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class wots_c_chain_count)
          (A ∘ R_chain_pre P)%sep
      + \sum_(0 <= s < wots_c_w.-2)
          AdvOf (SMUD_game shrincs_thf wots_c_hash_class wots_c_chain_count)
            (A ∘ R_ud P false s)%sep
      + AdvOf (PRF_game shrincs_khf_prf wots_c_chain_count)
          (A ∘ R_prf P (bytes 16) shrincs_prf (dBytes 16) false)%sep).
Proof.
refine (conj _ (conj _ _)).
- intros message_digest sk_seed pk_seed node_height node_index tree_balanced tree_depth signature.
  exact (security.wots_c_verify_sign node_height node_index tree_balanced tree_depth
           message_digest sk_seed pk_seed signature).
- exact shrincs_c_vsu.
- exact security.wots_c_secure_kots.
Qed.

(* Stateful SHRINCS: FXMSS over WOTS+C leaves. Key generation succeeds on
   every legal structure, honest signatures verify, and EU-CMA advantage is
   bounded in the random-oracle model for H_msg_sf. In the experiment the
   adversary chooses the structure and the stateless root before key
   generation. A forgery counts only on a (context, message) pair never
   submitted for signing, including submissions the signer refused. The bound
   holds for every adversary and has no time model: the SM-UD and SM-PRE
   reductions complete hash chains themselves once the public seed is known
   (up to about 2^72 evaluations), so reading those terms as numbers also
   assumes that evaluations at tweaks other than the challenge tweaks give no
   advantage. *)
Theorem shrincs_fxmss_correct_and_secure :
  (forall (seed : Bytes 48) (sf_structure : Bytes 2) (partner : Bytes 16),
     let tree_shape := nth (uint U8 0) sf_structure 0 in
     let tree_depth := Z.to_nat (wunsigned (nth (uint U8 0) sf_structure 1)) in
     ((tree_shape == FXMSS_SHAPE_BALANCED) && (1 <= tree_depth <= 64)%nat
     || (tree_shape == FXMSS_SHAPE_UNBALANCED) && (1 <= tree_depth)%nat)%bool ->
     exists seckey pubkey,
       shrincs_sf_keygen seed sf_structure partner = Some (seckey, pubkey))
  /\
  (forall seed sf_structure partner seckey pubkey message ctx state signature,
     shrincs_sf_keygen seed sf_structure partner = Some (seckey, pubkey) ->
     shrincs_sf_sign message ctx seckey state = Some signature ->
     shrincs_sf_verify message signature ctx pubkey = true)
  /\
  (forall (q_s q_h : nat) (LA : Locations)
          (c : raw_code (fxmss_sf_message × fxmss_sf_signature)%pack)
          (vc : ValidCode LA (stateful_rom.I_EUCMA_prefix fxmss_sf_scheme) c),
     let A := fxmss_forger LA c vc in
     AdvOf (fxmss_eucma_game q_s q_h) A
     <= AdvOf (PRF_game shrincs_khf_prf (2 ^ 64 * wots_c_chain_count).+1)
          (A ∘ fxmss_R_prf q_s q_h)%sep
      + AdvOf (PRF_game shrincs_khf_prf_msg q_s.+1)
          (A ∘ fxmss_R_prf_msg q_s q_h)%sep
      + ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
      + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
      + AdvOf (fxmss_grind_game (2 ^ 64))
          (A ∘ fxmss_R_grind q_s q_h)%sep
      + \sum_(0 <= s < wots_c_w.-2)
          AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                   (2 ^ 64 * wots_c_chain_count))
            (A ∘ fxmss_R_ud q_s q_h s)%sep
      + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
                 (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
          (A ∘ fxmss_R_chain_tcr q_s q_h)%sep
      + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
                 (2 ^ 64 * wots_c_chain_count))
          (A ∘ fxmss_R_chain_pre q_s q_h)%sep
      + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
          (A ∘ fxmss_R_compress q_s q_h)%sep
      + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
          (A ∘ fxmss_R_tree q_s q_h)%sep
      + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
          (A ∘ fxmss_R_paired q_s q_h)%sep).
Proof.
refine (conj _ (conj _ _)).
- exact fxmss_keygen_total.
- exact fxmss_sign_correct.
- exact fxmss_secure.
Qed.

(** Full SHRINCS key generation is total on legal stateful structures.
    Every signature returned by either signing path verifies, for every
    supplied optional randomizer. This is functional correctness of the
    specification; it asserts no C implementation.

    Classical-ROM EU-CMA security for both SHRINCS paths. Signing requests
    select a path; freshness excludes every submitted context-message pair.
    Only H_msg_sf is a random oracle. The other functions are the concrete
    specification functions in the public primitive games. The two shared
    PRFs are charged once each. There is no running-time model or numerical
    hardness assertion for SHA-256, HMAC, or H_msg_sl. The ITSR family
    includes the public seed and root as message context. This statement does
    not instantiate the analysis's independent-function domain-separation
    loss. [dspr.AdvOf] is a one-sided canonical success gap, not an absolute
    distinguishing advantage. The DSPR experiment takes its [(target, guess)]
    pair from the adversary's own final result, which a reduction linked
    below the forger cannot return. Both OpenPRE reductions therefore run
    the routed forger's code themselves, using it as a black box by linking
    it with the stateless simulation.

    The stateless WOTS chains pay sixteen SM-UD terms: fifteen hybrid legs,
    one per chain position, then a final hop that re-expresses every revealed
    chain node by a hidden uniform predecessor. The public SM-UD and SM-PRE
    games reserve their whole target class, so these terms are stated at
    chain-position classes: each leg at its position
    ([slh_wots_position_class s], [slh_wots_count * 35] targets) and the final
    hop, the chain collisions and the preimages at positions 0..14
    ([slh_wots_chain_class], [slh_wots_count * 35 * 15] targets). The final hop
    and preimage term query every position of every chain, fifteen times the
    one-per-chain count underlying the paper's [q2]. *)
Theorem shrincs_full_correct_and_secure :
  (forall (seed : Bytes 48) (sf_structure : Bytes 2),
     let tree_shape := nth (uint U8 0) sf_structure 0 in
     let tree_depth := Z.to_nat (wunsigned (nth (uint U8 0) sf_structure 1)) in
     ((tree_shape == FXMSS_SHAPE_BALANCED) && (1 <= tree_depth <= 64)%nat
     || (tree_shape == FXMSS_SHAPE_UNBALANCED) && (1 <= tree_depth)%nat)%bool ->
     exists seckey pubkey,
       shrincs_keygen seed sf_structure = Some (seckey, pubkey))
  /\
  (forall seed sf_structure seckey pubkey message ctx state opt_rand signature,
     shrincs_keygen seed sf_structure = Some (seckey, pubkey) ->
     shrincs_sign message ctx seckey state opt_rand = Some signature ->
     shrincs_verify message signature ctx pubkey = true)
  /\
  (forall (hedged : bool) (q_s q_h : nat) (LA : Locations)
          (c : raw_code (shrincs_message × shrincs_signature)%pack)
          (vc : ValidCode LA
                  (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c),
     let A := shrincs_forger hedged LA c vc in
     AdvOf (shrincs_eucma_game hedged q_s q_h) A
     <= AdvOf (prf.PRF_game shrincs_khf_prf
                 (2 ^ 64 * wots_c_chain_count +
                    (slh_wots_count * 35 + slh_fors_secret_count))%nat)
          (A ∘ shrincs_R_prf hedged q_s q_h true)%sep
      + AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
          (A ∘ shrincs_R_prf_msg hedged q_s q_h true)%sep
      + ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
      + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
      + AdvOf (fxmss_grind_game (2 ^ 64))
          (A ∘ shrincs_R_sf_grind hedged q_s q_h)%sep
      + \sum_(0 <= s < wots_c_w.-2)
          AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                   (2 ^ 64 * wots_c_chain_count))
            (A ∘ shrincs_R_sf_ud hedged q_s q_h s)%sep
      + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
                 (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
          (A ∘ shrincs_R_sf_chain_tcr hedged q_s q_h)%sep
      + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
                 (2 ^ 64 * wots_c_chain_count))
          (A ∘ shrincs_R_sf_chain_pre hedged q_s q_h)%sep
      + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
          (A ∘ shrincs_R_sf_compress hedged q_s q_h)%sep
      + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
          (A ∘ shrincs_R_sf_tree hedged q_s q_h)%sep
      + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
          (A ∘ shrincs_R_sf_paired hedged q_s q_h)%sep
      + AdvOf (shrincs_itsr_game q_s)
          (A ∘ shrincs_R_itsr hedged q_s q_h)%sep
      + \sum_(0 <= s < 15)
          AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s)
                   (slh_wots_count * 35)%nat)
            (A ∘ shrincs_R_sl_ud hedged q_s q_h s)%sep
      + AdvOf (SMUD_game shrincs_thf slh_wots_chain_class
                 (slh_wots_count * 35 * 15)%nat)
          (A ∘ shrincs_R_sl_ud_final hedged q_s q_h)%sep
      + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
                 (slh_wots_count * 35 * 15)%nat)
          (A ∘ shrincs_R_sl_chain_tcr hedged q_s q_h)%sep
      + AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class
                 (slh_wots_count * 35 * 15)%nat)
          (A ∘ shrincs_R_sl_chain_pre hedged q_s q_h)%sep
      + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                 slh_fors_secret_count)
          (A ∘ shrincs_R_fors_leaf_tcr hedged q_s q_h)%sep
      + AdvOf (SMTCR_game shrincs_thf slh_tree_class
                 (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
          (A ∘ shrincs_R_sl_tree hedged q_s q_h)%sep
      + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
          (A ∘ shrincs_R_fors_roots hedged q_s q_h)%sep
      + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
          (A ∘ shrincs_R_sl_compress hedged q_s q_h)%sep
      + 3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                     slh_fors_secret_count)
              (shrincs_R_fors_open_tcr hedged q_s q_h LA c vc)
      + dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
          (shrincs_R_fors_dspr hedged q_s q_h LA c vc)).
Proof.
have [hk hs] := FullProof.shrincs_full_correct.
refine (conj hk (conj hs _)).
exact shrincs_full_secure.
Qed.

(** In SUF-CMA the forger wins with any valid (context, message, signature)
    triple the signing oracle never returned, even after a failed attempt
    on that message. The EU-CMA terms recur with the same games. The
    remaining reductions cover fresh signatures on attempted messages. *)
Theorem shrincs_suf_secure :
  forall (hedged : bool) (q_s q_h : nat) (LA : Locations)
         (c : raw_code (shrincs_message × shrincs_signature)%pack)
         (vc : ValidCode LA
                 (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c),
    let A := shrincs_forger hedged LA c vc in
    AdvOf (shrincs_suf_game hedged q_s q_h) A
    <= AdvOf (prf.PRF_game shrincs_khf_prf
                (2 ^ 64 * wots_c_chain_count +
                   (slh_wots_count * 35 + slh_fors_secret_count))%nat)
         (A ∘ shrincs_R_prf hedged q_s q_h true)%sep
     + AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
         (A ∘ shrincs_R_prf_msg hedged q_s q_h true)%sep
     + ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
     + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
     + AdvOf (fxmss_grind_game (2 ^ 64))
         (A ∘ shrincs_R_sf_grind hedged q_s q_h)%sep
     + \sum_(0 <= s < wots_c_w.-2)
         AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                  (2 ^ 64 * wots_c_chain_count))
           (A ∘ shrincs_R_sf_ud hedged q_s q_h s)%sep
     + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
         (A ∘ shrincs_R_sf_chain_tcr hedged q_s q_h)%sep
     + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * wots_c_chain_count))
         (A ∘ shrincs_R_sf_chain_pre hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
         (A ∘ shrincs_R_sf_compress hedged q_s q_h)%sep
     + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
         (A ∘ shrincs_R_sf_tree hedged q_s q_h)%sep
     + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
         (A ∘ shrincs_R_sf_paired hedged q_s q_h)%sep
     + AdvOf (shrincs_itsr_game q_s)
         (A ∘ shrincs_R_itsr hedged q_s q_h)%sep
     + \sum_(0 <= s < 15)
         AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s)
                  (slh_wots_count * 35)%nat)
           (A ∘ shrincs_R_sl_ud hedged q_s q_h s)%sep
     + AdvOf (SMUD_game shrincs_thf slh_wots_chain_class
                (slh_wots_count * 35 * 15)%nat)
         (A ∘ shrincs_R_sl_ud_final hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
                (slh_wots_count * 35 * 15)%nat)
         (A ∘ shrincs_R_sl_chain_tcr hedged q_s q_h)%sep
     + AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class
                (slh_wots_count * 35 * 15)%nat)
         (A ∘ shrincs_R_sl_chain_pre hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                slh_fors_secret_count)
         (A ∘ shrincs_R_fors_leaf_tcr hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_tree_class
                (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
         (A ∘ shrincs_R_sl_tree hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
         (A ∘ shrincs_R_fors_roots hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
         (A ∘ shrincs_R_sl_compress hedged q_s q_h)%sep
     + 3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                    slh_fors_secret_count)
             (shrincs_R_fors_open_tcr hedged q_s q_h LA c vc)
     + dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
         (shrincs_R_fors_dspr hedged q_s q_h LA c vc)
     + AdvOf (prf.PRF_game shrincs_khf_prf
                (2 ^ 64 * wots_c_chain_count +
                   (slh_wots_count * 35 + slh_fors_secret_count))%nat)
         (A ∘ shrincs_R_same_prf hedged q_s q_h)%sep
     + AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
         (A ∘ shrincs_R_same_prf_msg hedged q_s q_h)%sep
     + ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
     + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
     + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
         (A ∘ shrincs_R_same_sf_tree hedged q_s q_h)%sep
     + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
         (A ∘ shrincs_R_same_sf_tree_binding hedged q_s q_h)%sep
     + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
         (A ∘ shrincs_R_same_sf_paired hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
         (A ∘ shrincs_R_same_sf_early_compress hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
         (A ∘ shrincs_R_same_sf_early_chain hedged q_s q_h)%sep
     + \sum_(0 <= s < wots_c_w.-2)
         AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                  (2 ^ 64 * wots_c_chain_count))
           (A ∘ shrincs_R_same_sf_ud hedged q_s q_h s)%sep
     + AdvOf (fxmss_grind_strong_game (2 ^ 64))
         (A ∘ shrincs_R_same_sf_grind hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
         (A ∘ shrincs_R_same_sf_compress hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
         (A ∘ shrincs_R_same_sf_chain_tcr hedged q_s q_h)%sep
     + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * wots_c_chain_count))
         (A ∘ shrincs_R_same_sf_chain_pre hedged q_s q_h)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
         (A ∘ shrincs_R_same_sl_compress hedged q_s q_h false)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
         (A ∘ shrincs_R_same_sl_compress hedged q_s q_h true)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_tree_class
                (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
         (A ∘ shrincs_R_same_sl_tree hedged q_s q_h false)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_tree_class
                (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
         (A ∘ shrincs_R_same_sl_tree hedged q_s q_h true)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
                (slh_wots_count * 35 * 15)%nat)
         (A ∘ shrincs_R_same_sl_chain_tcr hedged q_s q_h)%sep
     + AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class
                (slh_wots_count * 35 * 15)%nat)
         (A ∘ shrincs_R_same_sl_chain_pre hedged q_s q_h)%sep
     + AdvOf (SMUD_game shrincs_thf slh_wots_chain_class
                (slh_wots_count * 35 * 15)%nat)
         (A ∘ shrincs_R_same_sl_ud_final hedged q_s q_h)%sep
     + \sum_(0 <= s < 15)
         AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s)
                  (slh_wots_count * 35)%nat)
           (A ∘ shrincs_R_same_sl_ud hedged q_s q_h s)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
         (A ∘ shrincs_R_same_fors_roots hedged q_s q_h false)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
         (A ∘ shrincs_R_same_fors_roots hedged q_s q_h true)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                slh_fors_secret_count)
         (A ∘ shrincs_R_same_fors_leaf_tcr hedged q_s q_h false)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                slh_fors_secret_count)
         (A ∘ shrincs_R_same_fors_leaf_tcr hedged q_s q_h true)%sep
     + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
                (slh_wots_count * 35 * 15)%nat)
         (A ∘ shrincs_R_same_sl_chain_binding hedged q_s q_h)%sep
     + AdvOf (shrincs_itsr_game q_s)
         (A ∘ shrincs_R_same_itsr hedged q_s q_h)%sep
     + dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
         (shrincs_R_same_fors_dspr hedged q_s q_h LA c vc)
     + 3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                    slh_fors_secret_count)
             (shrincs_R_same_fors_open_tcr hedged q_s q_h LA c vc).
Proof. exact shrincs_suf_reduction. Qed.

Theorem sha256_c_correct :
  @VSU NullExtension.Espec nil nil sha256_QP (Hash.spec_sha256 :: nil) emp.
Proof. exact HashProof.sha256_c_correct. Qed.

(* ------------------------------------------------------------------ *)
(** ** Classical random-oracle bounds for the hash experiments

    These are separate random-function models of the primitive games.
    They do not replace the concrete functions in the full-scheme theorems
    above. HASH and evaluating CHECK calls share q; EVAL outside the
    reserved class is free. Only the ITSR bound depends on the target cap p.
    PRF and PRF_msg use independent keyed random functions. *)

Theorem shrincs_smtcr_rom_bound :
  forall (C : tweak -> bool) (p q : nat) (A : nom_package),
    ValidPackage (loc A) (smtcr_rom.I_SMTCR_rom shrincs_thf) A_export A ->
    AdvOf (shrincs_smtcr_rom_game C p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact smtcr_instances.shrincs_smtcr_rom_bound. Qed.

Theorem shrincs_smpre_rom_bound :
  forall (C : tweak -> bool) (p q : nat) (A : nom_package),
    ValidPackage (loc A) (smpre_rom.I_SMPRE_rom shrincs_thf) A_export A ->
    AdvOf (shrincs_smpre_rom_game C p q) A <= ((2 * q)%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof. exact smpre_instances.shrincs_smpre_rom_bound. Qed.

Theorem shrincs_smud_rom_bound :
  forall (C : tweak -> bool) (p q : nat) (A : nom_package),
    ValidPackage (loc A) (smud_rom.I_SMUD_rom shrincs_thf) A_export A ->
    AdvOf (shrincs_smud_rom_game C p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact smud_instances.shrincs_smud_rom_bound. Qed.

Theorem wots_c_grind_rom_bound :
  forall (q : nat) (A : nom_package),
    ValidPackage (loc A) (stcrp_rom.I_STCRP_rom shrincs_thf (bytes 32)) A_export A ->
    AdvOf (wots_c_grind_rom_game q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact grind_instances.wots_c_grind_rom_bound. Qed.

Theorem shrincs_prfs_rom_bound :
  (forall (p q : nat) (A : nom_package),
    ValidPackage (loc A) (prf_rom.I_PRF_rom shrincs_khf_prf) A_export A ->
    AdvOf (shrincs_prf_rom_game p q) A <= q%:R / ((2 ^ 128)%nat)%:R)
  /\
  (forall (p q : nat) (A : nom_package),
    ValidPackage (loc A) (prf_rom.I_PRF_rom shrincs_khf_prf_msg) A_export A ->
    AdvOf (shrincs_prf_msg_rom_game p q) A <= q%:R / ((2 ^ 128)%nat)%:R).
Proof.
split.
- exact prf_instances.shrincs_prf_rom_bound.
- exact prf_instances.shrincs_prf_msg_rom_bound.
Qed.

Theorem fxmss_grind_rom_bound :
  forall (p q : nat) (A : nom_package),
    ValidPackage (loc A) (stcrp_option_rom.I_STCRP_option_rom shrincs_thf (bytes 32)) A_export A ->
    AdvOf (fxmss_grind_rom_game p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact grind_instances.fxmss_grind_rom_bound. Qed.

(** Strong option grinding also counts a collision at another encoded
    counter on the same digest. The bound holds for every target cap. *)
Theorem fxmss_grind_strong_rom_bound :
  forall (p q : nat) (A : nom_package),
    ValidPackage (loc A) (stcrp_option_rom.I_STCRP_option_rom shrincs_thf (bytes 32))
      A_export A ->
    AdvOf (fxmss_grind_strong_rom_game p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
exact Shrincs.internal.ssprove.suf.grind.security.fxmss_grind_strong_rom_bound.
Qed.

Theorem shrincs_tcrx_rom_bound :
  forall (C : tweak -> bool) (partner : tweak -> tweak) (p q : nat)
         (A : nom_package),
    involutive partner -> (forall t, C (partner t) = C t) ->
    ValidPackage (loc A) (tcrx_rom.I_TCRX_rom shrincs_thf) A_export A ->
    AdvOf (shrincs_tcrx_rom_game C partner p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> C partner p q A partnerK partnerC.
exact (tcrx_instances.shrincs_tcrx_rom_bound C partner partnerK partnerC p q A).
Qed.

(** The parser pin connects the full-output ROM experiment to the concrete
    stateless message hash. Subtraction is natural; Pull(0,p)=0, so q=0
    gives the zero bound, as enforced by the terminal check's budget. *)
Theorem shrincs_itsr_rom_bound :
  (forall R m, shrincs_itsr_g R m =
    shrincs_itsr_parse m (kh_eval shrincs_itsr_khf R m))
  /\
  (forall (p q : nat) (A : nom_package),
    ValidPackage (loc A) (itsr_rom.I_ITSR_rom shrincs_itsr_khf) A_export A ->
    AdvOf (shrincs_itsr_rom_game p q) A <=
      q%:R * shrincs_itsr_bound.Gamma 10 p + shrincs_itsr_bound.Pull (q - 1) p).
Proof.
split.
- exact itsr_parser.shrincs_itsr_parse_pin.
- move=> p q A hA.
  rewrite -itsr_numeric.shared_boundE.
  exact (itsr_security.shrincs_itsr_rom_bound p q A hA).
Qed.

(** The analysis's stateless signing budget in concrete-bounds.tex is
    p <= 2^40. Gamma is 0.24 bits and the pull term 1.99 bits weaker than
    the paper's numbers. The bound holds for every q; beyond q = 2^128
    its right-hand side exceeds one. *)
Theorem shrincs_itsr_rom_numeric_bound :
  forall (p q : nat) (A : nom_package),
    ValidPackage (loc A) (itsr_rom.I_ITSR_rom shrincs_itsr_khf) A_export A ->
    (p <= 2 ^ 40)%nat ->
    AdvOf (shrincs_itsr_rom_game p q) A <=
      q%:R / ((2 ^ 130)%nat)%:R + ((q ^ 2)%nat)%:R / ((2 ^ 255)%nat)%:R.
Proof.
move=> p q A hA hp.
have hb := itsr_concrete_pull.shrincs_itsr_rom_concrete p q A hA hp.
by rewrite /shrincs_itsr_bound.inv_pow2 -natrX in hb.
Qed.

Theorem shrincs_fors_dspr_rom_bound :
  forall (p q : nat)
         (B : package (dspr_rom.I_DSPR_prefix shrincs_thf) dspr.candidate_export),
    dspr_rom.AdvOf (shrincs_fors_dspr_rom_game p q) B
    <= ((2 * (q-1))%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof. exact dspr_instances.shrincs_fors_dspr_rom_bound. Qed.
