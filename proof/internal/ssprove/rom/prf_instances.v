(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_instances

    Both headline PRFs draw their key uniformly from sixteen bytes. Each
    independent random-function model therefore has advantage at most
    q/2^128, for any FQUERY cap p and any valid adversary. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import prf prf_security.
From mathcomp Require Import reals distr realsum.

Import PackageNotation prf_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Lemma prf_bytes_key_uniform :
  Pr_fst (dBytes 16) = dmargin (bytes_unrank 16) (uniform (256 ^ 16)%nat).π2.
Proof.
exact: (bytes_sampler_transport dByte byte_sampler_uniform dBytes erefl
  (fun _ => erefl) 16).
Qed.

Theorem shrincs_prf_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_PRF_rom shrincs_khf_prf) A_export A ->
  AdvOf (PRF_rom shrincs_khf_prf p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hb := prf_rom_bound shrincs_khf_prf (dBytes_lossless 16)
  (dBytes_lossless 16) (256 ^ 16)%nat (byte_card_positive 16)
  (bytes_unrank 16) (can_inj (bytes_unrankK 16)) prf_bytes_key_uniform p q A vA.
by rewrite byte_card_bits in hb.
Qed.

Theorem shrincs_prf_msg_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_PRF_rom shrincs_khf_prf_msg) A_export A ->
  AdvOf (PRF_rom shrincs_khf_prf_msg p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hb := prf_rom_bound shrincs_khf_prf_msg (dBytes_lossless 16)
  (dBytes_lossless 16) (256 ^ 16)%nat (byte_card_positive 16)
  (bytes_unrank 16) (can_inj (bytes_unrankK 16)) prf_bytes_key_uniform p q A vA.
by rewrite byte_card_bits in hb.
Qed.
