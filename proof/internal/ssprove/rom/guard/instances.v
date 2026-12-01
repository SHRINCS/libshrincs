(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.instances

    The public SHRINCS instances inherit the bit-independent HASH guards.
    These fixed-call adversaries also exercise shared-budget exhaustion. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom.guard Require Import smtcr smpre smud prf tcrx itsr dspr.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma shrincs_smtcr_rom_hash_bit_independent (C : tweak -> bool) (p q n : nat)
    (x : smtcr_rom.hash_input shrincs_thf) (answer : bool) :
  AdvOf (shrincs_smtcr_rom_game C p q)
    (guard_calls (smtcr_rom.HASH, (smtcr_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: smtcr_rom_hash_bit_independent. Qed.

Lemma shrincs_smpre_rom_hash_bit_independent (C : tweak -> bool) (p q n : nat)
    (x : smud_rom.hash_input shrincs_thf) (answer : bool) :
  AdvOf (shrincs_smpre_rom_game C p q)
    (guard_calls (smpre_rom.HASH, (smud_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: smpre_rom_hash_bit_independent. Qed.

Lemma shrincs_smud_rom_hash_bit_independent (C : tweak -> bool) (p q n : nat)
    (x : smud_rom.hash_input shrincs_thf) (answer : bool) :
  AdvOf (shrincs_smud_rom_game C p q)
    (guard_calls (smud_rom.HASH, (smud_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: smud_rom_hash_bit_independent. Qed.

Lemma shrincs_prf_rom_hash_bit_independent (p q n : nat)
    (x : prf_rom.hash_input shrincs_khf_prf) (answer : bool) :
  AdvOf (shrincs_prf_rom_game p q)
    (guard_calls (prf_rom.HASH, (prf_rom.hash_input shrincs_khf_prf, kh_N shrincs_khf_prf))
      x n answer) = 0%R.
Proof. exact: prf_rom_hash_bit_independent. Qed.

Lemma shrincs_prf_msg_rom_hash_bit_independent (p q n : nat)
    (x : prf_rom.hash_input shrincs_khf_prf_msg) (answer : bool) :
  AdvOf (shrincs_prf_msg_rom_game p q)
    (guard_calls (prf_rom.HASH, (prf_rom.hash_input shrincs_khf_prf_msg, kh_N shrincs_khf_prf_msg))
      x n answer) = 0%R.
Proof. exact: prf_rom_hash_bit_independent. Qed.

Lemma shrincs_tcrx_rom_hash_bit_independent (C : tweak -> bool)
    (partner : tweak -> tweak) (p q n : nat)
    (x : tcrx_rom.hash_input shrincs_thf) (answer : bool) :
  AdvOf (shrincs_tcrx_rom_game C partner p q)
    (guard_calls (tcrx_rom.HASH, (tcrx_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: tcrx_rom_hash_bit_independent. Qed.

Lemma fxmss_tcrx_rom_hash_bit_independent (p q n : nat)
    (x : tcrx_rom.hash_input shrincs_thf) (answer : bool) :
  AdvOf (fxmss_tcrx_rom_game p q)
    (guard_calls (tcrx_rom.HASH, (tcrx_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: tcrx_rom_hash_bit_independent. Qed.

Lemma shrincs_itsr_rom_hash_bit_independent (p q n : nat)
    (x : itsr_rom.hash_input shrincs_itsr_khf) (answer : bool) :
  AdvOf (shrincs_itsr_rom_game p q)
    (guard_calls (itsr_rom.HASH,
      (itsr_rom.hash_input shrincs_itsr_khf, kh_N shrincs_itsr_khf))
      x n answer) = 0%R.
Proof. exact: itsr_rom_hash_bit_free. Qed.

Lemma shrincs_fors_dspr_rom_hash_bit_independent (p q n : nat)
    (x : dspr_rom.hash_input shrincs_thf) (answer : bool) :
  AdvOf (shrincs_fors_dspr_rom_game p q)
    (guard_calls (dspr_rom.HASH, (dspr_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: dspr_rom_hash_bit_independent. Qed.
