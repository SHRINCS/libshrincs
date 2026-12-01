(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_security

    Classical random-oracle ITSR security for every nominal adversary.
    HASH and the terminal candidate evaluation share q; challenge-log
    evaluations remain free. The exact pull term uses d = q - 1. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_parser itsr_numeric itsr_zero itsr_mixture itsr_bits
  completion smud_warm nominal_extra.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_bits itsr_numeric
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.
Local Opaque inv_pow2 Gamma.

Lemma itsr_public_code_bound p d L
    (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf))
    (A : choiceType) (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c) a :
  `|dfst (Pr_code (code_link c
      (ITSR_rom shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p d.+1 true))
      empty_heap) a -
    dfst (Pr_code (code_link c
      (ITSR_rom shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p d.+1 false))
      empty_heap) a| <= d.+1%:R * Gamma 10 p + Pull d p.
Proof.
rewrite -2!completed_fst_some
  (public_frozen_output p d.+1 true L sepL A c vc)
  (public_frozen_output p d.+1 false L sepL A c vc).
rewrite 2!pr_pred1 2!pr_dmargin.
exact: mixture_bits_bound p d L sepL A c vc _.
Qed.

Theorem shrincs_itsr_rom_bound_positive p d (A : nom_package) :
  ValidPackage (loc A) (I_ITSR_rom shrincs_itsr_khf) A_export A ->
  AdvOf (ITSR_rom shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p d.+1) A <=
    d.+1%:R * Gamma 10 p + Pull d p.
Proof.
apply: (adv_nom_ind_extra _ _ _ (I_ITSR_rom shrincs_itsr_khf)
  (itsr_trace.locations shrincs_itsr_khf)
  (fun x => x <= d.+1%:R * Gamma 10 p + Pull d p)).
move=>A' LA vA _ _ _ sep.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (itsr_public_code_bound p d LA sep _ _ vc true).
Qed.

Theorem shrincs_itsr_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_ITSR_rom shrincs_itsr_khf) A_export A ->
  AdvOf (ITSR_rom shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p q) A <=
    shared_bound p q.
Proof.
case:q=>[|d] hA.
- by rewrite (itsr_rom_zero_bound shrincs_itsr_khf shrincs_itsr_entry
    shrincs_itsr_parse p A hA).
- exact: shrincs_itsr_rom_bound_positive.
Qed.

Theorem shrincs_itsr_rom_query_bound p q (A : nom_package) :
  (1 <= q)%nat ->
  ValidPackage (loc A) (I_ITSR_rom shrincs_itsr_khf) A_export A ->
  AdvOf (ITSR_rom shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p q) A <=
    q%:R * Gamma 10 p + Pull (q - 1) p.
Proof.
case:q=>[|d] // _ hA.
rewrite subn1; exact:shrincs_itsr_rom_bound_positive.
Qed.

Theorem shrincs_itsr_rom_table6_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_ITSR_rom shrincs_itsr_khf) A_export A ->
  AdvOf (ITSR_rom shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p q) A <=
    q.+1%:R * Gamma 10 p + Pull q p.
Proof.
move=>hA; apply:le_trans (shrincs_itsr_rom_bound p q A hA) _.
exact:shared_bound_table6.
Qed.
