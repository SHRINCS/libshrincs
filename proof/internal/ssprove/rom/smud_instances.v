(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_instances

    SHRINCS samples hidden inputs uniformly from the sixteen-byte support
    inside the unbounded byte-list message type. Thus the generic q/N
    bound is q/2^128 for every target class and challenge cap. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import smud smud_security.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Definition shrincs_hidden_input (i : 'I_(256 ^ 16)) : th_M shrincs_thf :=
  tval (bytes_unrank 16 i).

Lemma shrincs_hidden_input_inj : injective shrincs_hidden_input.
Proof.
move=> x y he.
apply: (can_inj (bytes_unrankK 16)).
exact: val_inj he.
Qed.

Lemma shrincs_hidden_input_uniform :
  Pr_fst (th_dM shrincs_thf) =
  dmargin shrincs_hidden_input (uniform (256 ^ 16)%nat).π2.
Proof.
change (Pr_fst (x ← dBytes 16 ;; ret (tval x)) =
  dmargin shrincs_hidden_input (uniform (256 ^ 16)%nat).π2).
rewrite (Pr_fst_bind (prog_valid (dBytes 16))).
under eq_dlet do rewrite Pr_fst_ret.
rewrite (bytes_sampler_transport dByte byte_sampler_uniform dBytes erefl (fun _ => erefl) 16).
rewrite defer.dlet_dmargin_ext.
by [].
Qed.

Theorem shrincs_smud_rom_bound (C : tweak -> bool) p q (A : nom_package) :
  ValidPackage (loc A) (I_SMUD_rom shrincs_thf) A_export A ->
  AdvOf (SMUD_rom shrincs_thf C p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> vA.
have hM : LosslessCode (th_dM shrincs_thf) :=
  dBytes_map_lossless 16 _ (fun x => tval x).
have hb := smud_rom_bound shrincs_thf hM (dBytes_lossless 16)
  (dBytes_lossless 16) (256 ^ 16)%nat (byte_card_positive 16)
  shrincs_hidden_input shrincs_hidden_input_inj shrincs_hidden_input_uniform C p q A vA.
by rewrite byte_card_bits in hb.
Qed.

Corollary wots_c_smud_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMUD_rom shrincs_thf) A_export A ->
  AdvOf (SMUD_rom shrincs_thf wots_c_hash_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smud_rom_bound. Qed.

Corollary slh_wots_position_smud_rom_bound s p q (A : nom_package) :
  ValidPackage (loc A) (I_SMUD_rom shrincs_thf) A_export A ->
  AdvOf (SMUD_rom shrincs_thf (slh_wots_position_class s) p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smud_rom_bound. Qed.

Corollary slh_wots_chain_smud_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_SMUD_rom shrincs_thf) A_export A ->
  AdvOf (SMUD_rom shrincs_thf slh_wots_chain_class p q) A
  <= q%:R / ((2 ^ 128)%nat)%:R.
Proof. exact: shrincs_smud_rom_bound. Qed.
