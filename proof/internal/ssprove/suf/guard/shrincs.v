(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.guard.shrincs

    Repeated calls to any one SHRINCS oracle with ignored replies have
    zero advantage. This includes missing setup, budget exhaustion and
    repeated terminal checks in both signing modes. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.suf Require Import guard.experiment instances.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (hedged : bool) (q_s q_h : nat).

Lemma shrincs_suf_calls (o : opsig) (x : src o) n answer :
  fhas (path_rom.I_EUCMA (shrincs_rom_scheme hedged)) o ->
  AdvOf (Shrincs.internal.ssprove.suf.instances.shrincs_suf_game hedged q_s q_h)
    (guard_calls o x n answer) = 0%R.
Proof. exact (suf_calls (shrincs_rom_scheme hedged) q_s q_h o x n answer). Qed.

Lemma shrincs_same_calls (o : opsig) (x : src o) n answer :
  fhas (path_rom.I_EUCMA (shrincs_rom_scheme hedged)) o ->
  AdvOf (Shrincs.internal.ssprove.suf.instances.shrincs_same_game hedged q_s q_h)
    (guard_calls o x n answer) = 0%R.
Proof. exact (same_calls (shrincs_rom_scheme hedged) q_s q_h o x n answer). Qed.

End Guards.
