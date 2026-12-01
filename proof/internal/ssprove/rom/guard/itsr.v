(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.itsr

    ITSR protocol and shared-budget aborts are independent of the bit.
    IQUERY still returns only the key. HASH exposes the full sampled output. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle itsr.
From mathcomp Require Import distr.

Import PackageNotation games.itsr itsr_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E})
  (p q : nat).

Lemma itsr_rom_query_bit_free (m : kh_M F) n answer :
  AdvOf (ITSR_rom F E parse p q)
    (guard_calls (IQUERY, (kh_M F, kh_K F)) m n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma itsr_rom_hash_bit_free (x : hash_input F) n answer :
  AdvOf (ITSR_rom F E parse p q)
    (guard_calls (HASH, (hash_input F, kh_N F)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma itsr_rom_query_done_abort b (m : kh_M F) h :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (ITSR_rom F E parse p q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h.
Proof.
move=> hd.
simplify_linking.
by rewrite Pr_code_get hd /=.
Qed.

Lemma itsr_rom_query_budget_abort b (m : kh_M F) h :
  get_heap h itsr_done_loc = false ->
  (p <= get_heap h itsr_count_loc)%nat ->
  Pr_code (resolve (ITSR_rom F E parse p q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h.
Proof.
move=> hd hp.
simplify_linking.
by rewrite Pr_code_get hd /= Pr_code_get ltnNge hp /=.
Qed.

Lemma itsr_rom_check_done_abort b (x : hash_input F) h :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (ITSR_rom F E parse p q b)
    (ICHECK, (hash_input F, 'bool)) x) h = Pr_code fail h.
Proof.
move=> hd.
simplify_linking.
by rewrite Pr_code_get hd /=.
Qed.

Lemma itsr_rom_hash_done_abort b (x : hash_input F) h :
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (ITSR_rom F E parse p q b)
    (HASH, (hash_input F, kh_N F)) x) h = Pr_code fail h.
Proof.
move=> hd.
simplify_linking.
by rewrite Pr_code_get hd /=.
Qed.

Lemma itsr_rom_check_budget_abort b (x : hash_input F) h :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (ITSR_rom F E parse p q b)
    (ICHECK, (hash_input F, 'bool)) x) h = Pr_code fail h.
Proof.
move=> hq.
simplify_linking.
rewrite Pr_code_get.
case: (get_heap h itsr_done_loc) => //=.
rewrite Pr_code_put Pr_code_get /rom_charge Pr_code_get
  get_set_heap_neq // ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma itsr_rom_hash_budget_abort b (x : hash_input F) h :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (ITSR_rom F E parse p q b)
    (HASH, (hash_input F, kh_N F)) x) h = Pr_code fail h.
Proof.
move=> hq.
simplify_linking.
rewrite Pr_code_get.
case: (get_heap h itsr_done_loc) => //=.
rewrite /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma itsr_rom_check_zero_budget (x : hash_input F) answer :
  AdvOf (ITSR_rom F E parse p 0)
    (guard_calls (ICHECK, (hash_input F, 'bool)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite !Pr_code_get /= !Pr_code_put !Pr_code_get
  !Pr_code_sample !dlet_null_ext.
Qed.

End Guards.
