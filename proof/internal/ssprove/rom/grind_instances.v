(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_instances

    The concrete grinding encoding separates anchor/message slices, and
    both the seed and output spaces have cardinality 2^128. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_encoding grind_security grind_raw_security smtcr_instances.
From mathcomp Require Import reals distr realsum.
Import PackageNotation stcrp_option_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Theorem fxmss_grind_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_STCRP_option_rom shrincs_thf (bytes 32)) A_export A ->
  AdvOf (STCRP_option_rom shrincs_thf wots_c_grind_class (bytes 32)
    grinding_anchor wots_c_grind_enc wots_c_grind_prp wots_c_counter_max p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hb := stcrp_option_rom_bound shrincs_thf (bytes 32) wots_c_grind_class
  grinding_anchor wots_c_grind_enc grinding_decode (fun t m i ht _ => grinding_decode_encoding t m i ht)
  grinding_decode_outside wots_c_grind_prp wots_c_counter_max p q
  (dBytes_lossless 16) (dBytes_lossless 16)
  (256 ^ 16)%nat (byte_card_positive 16)
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform A vA.
by rewrite byte_card_bits in hb.
Qed.

Theorem wots_c_grind_rom_bound q (A : nom_package) :
  ValidPackage (loc A) (stcrp_rom.I_STCRP_rom shrincs_thf (bytes 32)) A_export A ->
  AdvOf (stcrp_rom.STCRP_rom shrincs_thf wots_c_grind_class (bytes 32)
    wots_c_grind_enc wots_c_grind_prp wots_c_counter_max 1 q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hb := stcrp_rom_bound shrincs_thf (bytes 32) wots_c_grind_class
  grinding_anchor wots_c_grind_enc grinding_decode
  (fun t m i ht _ => grinding_decode_encoding t m i ht)
  grinding_decode_outside wots_c_grind_prp wots_c_counter_max 1 q (leqnn 1)
  (dBytes_lossless 16) (dBytes_lossless 16)
  (256 ^ 16)%nat (byte_card_positive 16)
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform A vA.
by rewrite byte_card_bits in hb.
Qed.
