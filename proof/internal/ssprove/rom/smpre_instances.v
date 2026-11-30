(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_instances

    SHRINCS hidden inputs and outputs each have uniform sixteen-byte
    support. Thus SM-PRE has advantage at most 2q/2^128, for both
    headline classes and every target cap and valid adversary. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import smud_instances smpre smpre_security.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smpre_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Theorem shrincs_smpre_rom_bound (C : tweak -> bool) p q (A : nom_package) :
  ValidPackage (loc A) (I_SMPRE_rom shrincs_thf) A_export A ->
  AdvOf (SMPRE_rom shrincs_thf C p q) A <= ((2 * q)%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hM : LosslessCode (th_dM shrincs_thf) :=
  dBytes_map_lossless 16 _ (fun x => tval x).
have huN : Pr_fst (th_dN shrincs_thf) =
    dmargin (bytes_unrank 16) (uniform (256 ^ 16)%nat).π2.
{ exact: (bytes_sampler_transport dByte byte_sampler_uniform dBytes erefl
    (fun _ => erefl) 16). }
have hb := smpre_rom_bound shrincs_thf hM (dBytes_lossless 16)
  (dBytes_lossless 16) (256 ^ 16)%nat (256 ^ 16)%nat
  (byte_card_positive 16) (byte_card_positive 16)
  shrincs_hidden_input shrincs_hidden_input_inj shrincs_hidden_input_uniform
  (bytes_unrank 16) (can_inj (bytes_unrankK 16)) huN C p q A vA.
rewrite byte_card_bits -mulrDl -natrD addnn -mul2n in hb.
exact: hb.
Qed.

Corollary wots_c_smpre_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMPRE_rom shrincs_thf) A_export A ->
  AdvOf (SMPRE_rom shrincs_thf wots_c_hash_class p q) A
  <= ((2 * q)%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smpre_rom_bound. Qed.

Corollary slh_wots_chain_smpre_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMPRE_rom shrincs_thf) A_export A ->
  AdvOf (SMPRE_rom shrincs_thf slh_wots_chain_class p q) A
  <= ((2 * q)%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smpre_rom_bound. Qed.
