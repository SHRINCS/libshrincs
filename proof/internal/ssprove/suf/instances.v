(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.instances

    Strong unforgeability of the full scheme splits into ordinary EU-CMA
    and a fresh signature on an attempted context and message. The public
    security theorem bounds the first term for this same canonical prefix.
    The second term remains a separate reduction problem. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes theorem.
From Shrincs.internal.ssprove.shrincs Require Import prf.reduction theorem.
From Shrincs.internal.ssprove.suf Require Import games split.
From mathcomp Require Import reals.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Definition shrincs_suf_game (hedged : bool) (q_s q_h : nat) :=
  SUF_game (shrincs_rom_scheme hedged) q_s q_h.

Definition shrincs_same_game (hedged : bool) (q_s q_h : nat) :=
  SAME_game (shrincs_rom_scheme hedged) q_s q_h.

Section Instantiation.
Context (hedged : bool) (q_s q_h : nat) (LA : Locations)
  (c : raw_code (shrincs_message × shrincs_signature)%pack)
  (vc : ValidCode LA (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c).

Theorem shrincs_suf_split :
  let A := shrincs_forger hedged LA c vc in
  AdvOf (shrincs_suf_game hedged q_s q_h) A =
    AdvOf (shrincs_eucma_game hedged q_s q_h) A +
    AdvOf (shrincs_same_game hedged q_s q_h) A.
Proof. exact: (suf_split (shrincs_rom_scheme hedged) q_s q_h LA c vc). Qed.

(** The EU-CMA right-hand side of [shrincs_full_correct_and_secure].
    In particular, the last summand is the signed DSPR advantage. *)
Definition shrincs_eucma_bound : Axioms.R :=
  let A := shrincs_forger hedged LA c vc in
  AdvOf (prf.PRF_game shrincs_khf_prf
              (2 ^ 64 * wots_c_chain_count +
                 (slh_wots_count * 35 + slh_fors_secret_count))%nat)
       (A ∘ shrincs_R_prf hedged q_s q_h true)%sep
   + AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
       (A ∘ shrincs_R_prf_msg hedged q_s q_h true)%sep
   + ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
   + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
   + AdvOf (fxmss_grind_game (2 ^ 64))
       (A ∘ shrincs_R_sf_grind hedged q_s q_h)%sep
   + \sum_(0 <= s < wots_c_w.-2)
       AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * wots_c_chain_count))
         (A ∘ shrincs_R_sf_ud hedged q_s q_h s)%sep
   + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
       (A ∘ shrincs_R_sf_chain_tcr hedged q_s q_h)%sep
   + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * wots_c_chain_count))
       (A ∘ shrincs_R_sf_chain_pre hedged q_s q_h)%sep
   + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
       (A ∘ shrincs_R_sf_compress hedged q_s q_h)%sep
   + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
       (A ∘ shrincs_R_sf_tree hedged q_s q_h)%sep
   + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
       (A ∘ shrincs_R_sf_paired hedged q_s q_h)%sep
   + AdvOf (shrincs_itsr_game q_s)
       (A ∘ shrincs_R_itsr hedged q_s q_h)%sep
   + \sum_(0 <= s < 15)
       AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s)
                (slh_wots_count * 35)%nat)
         (A ∘ shrincs_R_sl_ud hedged q_s q_h s)%sep
   + AdvOf (SMUD_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_ud_final hedged q_s q_h)%sep
   + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_chain_tcr hedged q_s q_h)%sep
   + AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_sl_chain_pre hedged q_s q_h)%sep
   + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
              slh_fors_secret_count)
       (A ∘ shrincs_R_fors_leaf_tcr hedged q_s q_h)%sep
   + AdvOf (SMTCR_game shrincs_thf slh_tree_class
              (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
       (A ∘ shrincs_R_sl_tree hedged q_s q_h)%sep
   + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
       (A ∘ shrincs_R_fors_roots hedged q_s q_h)%sep
   + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
       (A ∘ shrincs_R_sl_compress hedged q_s q_h)%sep
   + 3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                  slh_fors_secret_count)
           (shrincs_R_fors_open_tcr hedged q_s q_h LA c vc)
   + dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
       (shrincs_R_fors_dspr hedged q_s q_h LA c vc).

Corollary shrincs_suf_bound :
  let A := shrincs_forger hedged LA c vc in
  AdvOf (shrincs_suf_game hedged q_s q_h) A <=
    shrincs_eucma_bound + AdvOf (shrincs_same_game hedged q_s q_h) A.
Proof.
  cbv zeta.
  rewrite shrincs_suf_split.
  apply: lerD; last exact: lexx.
  exact: (proj2 (proj2 shrincs_full_correct_and_secure) hedged q_s q_h LA c vc).
Qed.

End Instantiation.
