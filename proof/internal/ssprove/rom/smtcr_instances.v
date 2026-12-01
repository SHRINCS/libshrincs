(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_instances

    SHRINCS samples public seeds and outputs uniformly from sixteen-byte
    tuples. The generic shared-budget bound is therefore q/2^128. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import smtcr smtcr_security.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Definition shrincs_rom_word (i : 'I_(256 ^ 16)) : th_N shrincs_thf :=
  bytes_unrank 16 i.

Lemma shrincs_rom_word_inj : injective shrincs_rom_word.
Proof. exact: (can_inj (bytes_unrankK 16)). Qed.

Lemma shrincs_rom_word_uniform :
  Pr_fst (th_dN shrincs_thf) =
  dmargin shrincs_rom_word (uniform (256 ^ 16)%nat).π2.
Proof.
exact: (bytes_sampler_transport dByte byte_sampler_uniform dBytes erefl (fun _ => erefl) 16).
Qed.

Theorem shrincs_smtcr_rom_bound (C : tweak -> bool) p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf C p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hb := smtcr_rom_bound shrincs_thf (dBytes_lossless 16) (dBytes_lossless 16)
  (256 ^ 16)%nat (byte_card_positive 16)
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform C p q A vA.
by rewrite byte_card_bits in hb.
Qed.

Corollary wots_c_pk_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf wots_c_pk_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.

Corollary wots_c_hash_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf wots_c_hash_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.

Corollary slh_wots_chain_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf slh_wots_chain_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.

Corollary slh_fors_leaf_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf slh_fors_leaf_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.

Corollary slh_tree_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf slh_tree_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.

Corollary slh_fors_roots_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf slh_fors_roots_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.

Corollary slh_wots_pk_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf slh_wots_pk_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.

Corollary fxmss_tree_smtcr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom shrincs_thf) A_export A ->
  AdvOf (SMTCR_rom shrincs_thf fxmss_tree_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smtcr_rom_bound. Qed.
