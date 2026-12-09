(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.grind_instances

    The public grinding aliases inherit the bit-independent HASH guards. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom.guard Require Import stcrp_rom stcrp_option_rom.
Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma wots_c_grind_rom_hash_bit_independent q n
    (x : stcrp_rom.hash_input shrincs_thf) answer :
  AdvOf (wots_c_grind_rom_game q)
    (guard_calls (stcrp_rom.HASH, (stcrp_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: stcrp_rom_hash_bit_independent. Qed.

Lemma fxmss_grind_rom_hash_bit_independent p q n
    (x : stcrp_option_rom.hash_input shrincs_thf) answer :
  AdvOf (fxmss_grind_rom_game p q)
    (guard_calls (stcrp_option_rom.HASH,
      (stcrp_option_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) = 0%R.
Proof. exact: stcrp_option_rom_hash_bit_independent. Qed.
