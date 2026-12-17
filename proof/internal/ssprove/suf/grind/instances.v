(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.instances

    Both strong games use the FXMSS anchor, two-byte counter encoding,
    digit-sum test and search limit. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.suf.grind Require Import experiment.

Definition fxmss_grind_strong_game (p : nat) :=
  stcrp_option_strong.STCRP_option_strong_game
    shrincs_thf wots_c_grind_class (bytes 32) grinding_anchor
    wots_c_grind_enc wots_c_grind_prp wots_c_counter_max p.

Definition fxmss_grind_strong_rom_game p q :=
  stcrp_option_strong_rom.STCRP_option_strong_rom
    shrincs_thf wots_c_grind_class (bytes 32) grinding_anchor
    wots_c_grind_enc wots_c_grind_prp wots_c_counter_max p q.
