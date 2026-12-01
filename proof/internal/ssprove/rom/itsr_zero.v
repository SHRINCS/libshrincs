(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_zero

    At shared budget zero every terminal check aborts before the bit.
    This proves zero advantage for arbitrary adaptive adversaries, including
    ones that make key queries or never check. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import itsr nominal_extra.
From Shrincs.internal.ssprove.rom.guard Require Import itsr.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Zero.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E})
  (p : nat).

Lemma zero_oracle o x h : fhas (I_ITSR_rom F) o ->
  Pr_code (resolve (ITSR_rom F E parse p 0 true) o x) h =
  Pr_code (resolve (ITSR_rom F E parse p 0 false) o x) h.
Proof.
move=> ho; fmap_invert ho.
- by simplify_linking.
- by rewrite !itsr_rom_check_budget_abort.
- by rewrite !itsr_rom_hash_budget_abort.
Qed.

Lemma zero_code L {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom F) c) : forall h,
  Pr_code (code_link c (ITSR_rom F E parse p 0 true)) h =
  Pr_code (code_link c (ITSR_rom F E parse p 0 false)) h.
Proof.
induction vc as [a | o x k ho hk ih | l k hl hk ih |
  l v k hl hk ih | op k hk ih]; move=> h.
- by [].
- cbn [code_link].
  rewrite !Pr_code_bind (zero_oracle o x h ho).
  apply: eq_dlet => -[a s].
  exact: ih.
- cbn [code_link].
  rewrite !Pr_code_get.
  exact: ih.
- cbn [code_link].
  rewrite !Pr_code_put.
  exact: ih.
- cbn [code_link].
  rewrite !Pr_code_sample.
  apply: eq_dlet => a.
  exact: ih.
Qed.

Theorem itsr_rom_zero_bound (A : nom_package) :
  ValidPackage (loc A) (I_ITSR_rom F) A_export A ->
  AdvOf (ITSR_rom F E parse p 0) A = 0.
Proof.
apply: (adv_nom_ind_extra _ _ _ (I_ITSR_rom F) emptym (fun x => x = 0)).
move=> A' LA vA _ _ _ _.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link (zero_code LA _ vc empty_heap).
by rewrite subrr normr0.
Qed.

End Zero.
