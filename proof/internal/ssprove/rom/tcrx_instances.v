(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_instances

    The sixteen-byte SHRINCS public seed and output samplers give q/2^128.
    FXMSS pairs leaf and commitment tweaks by a class-preserving involution,
    so its TCRX instance satisfies the generic orbit bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params.
From Shrincs.internal.ssprove.rom Require Import
  tcrx tcrx_security smtcr_instances.
From mathcomp Require Import reals distr realsum.

Import PackageNotation tcrx_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Theorem shrincs_tcrx_rom_bound (C : tweak -> bool) (partner : tweak -> tweak)
    (partnerK : involutive partner)
    (partnerC : forall t, C (partner t) = C t) p q (A : nom_package) :
  ValidPackage (loc A) (I_TCRX_rom shrincs_thf) A_export A ->
  AdvOf (TCRX_rom shrincs_thf C partner p q) A
    <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hb := tcrx_rom_bound shrincs_thf C partner p q partnerK partnerC
  (dBytes_lossless 16) (dBytes_lossless 16)
  (256 ^ 16)%nat (byte_card_positive 16)
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform A vA.
by rewrite byte_card_bits in hb.
Qed.

Corollary fxmss_tcrx_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_TCRX_rom shrincs_thf) A_export A ->
  AdvOf (TCRX_rom shrincs_thf fxmss_paired_class fxmss_partner p q) A
    <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
exact: (shrincs_tcrx_rom_bound fxmss_paired_class fxmss_partner
  shrincs_fxmss_partner_involutive shrincs_fxmss_partner_class).
Qed.
