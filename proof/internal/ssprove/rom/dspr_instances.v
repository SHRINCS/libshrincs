(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_instances

    The SHRINCS FORS DSPR game has sixteen-byte inputs and outputs. Its
    random-oracle advantage is at most 2(q-1)/2^128, for every target cap.
    The concrete headline cap is the virtual hypertree's FORS secret count. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import dspr dspr_numeric dspr_security.
From mathcomp Require Import reals distr realsum.

Import PackageNotation dspr_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Definition shrincs_fors_dspr_rom_game p q :=
  DSPR_rom shrincs_thf shrincs_fors_dspr_encode slh_fors_leaf_class p q.

Theorem shrincs_dspr_rom_bound (C : tweak -> bool) p q
    (B : package (I_DSPR_prefix shrincs_thf) dspr.candidate_export) :
  dspr_rom.AdvOf (DSPR_rom shrincs_thf shrincs_fors_dspr_encode C p q) B <=
    ((2 * (q-1))%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof.
have he : injective shrincs_fors_dspr_encode := val_inj.
have hn : (1 < 256 ^ 16)%nat by rewrite -{1}(expn0 256) ltn_exp2l.
have hc : #|dspr.finite_node| = (256 ^ 16)%nat := card_bytes 16.
have hu : Pr_fst (th_dN shrincs_thf) =
    dmargin (bytes_unrank 16) (uniform (256 ^ 16)%nat).π2.
{ exact: (bytes_sampler_transport dByte byte_sampler_uniform dBytes erefl
    (fun _ => erefl) 16). }
have hb := dspr_rom_bound shrincs_thf shrincs_fors_dspr_encode C p q B
  he (dBytes_lossless 16) (256 ^ 16)%nat hn hc
  (bytes_unrank 16) (can_inj (bytes_unrankK 16)) hu.
rewrite byte_card_bits in hb.
by rewrite natrM; exact: hb.
Qed.

Corollary shrincs_fors_dspr_rom_bound p q
    (B : package (I_DSPR_prefix shrincs_thf) dspr.candidate_export) :
  dspr_rom.AdvOf (shrincs_fors_dspr_rom_game p q) B <=
    ((2 * (q-1))%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_dspr_rom_bound. Qed.

Corollary slh_fors_dspr_rom_bound q
    (B : package (I_DSPR_prefix shrincs_thf) dspr.candidate_export) :
  dspr_rom.AdvOf (shrincs_fors_dspr_rom_game slh_fors_secret_count q) B <=
    ((2 * (q-1))%nat)%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_fors_dspr_rom_bound. Qed.
