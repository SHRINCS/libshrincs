(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.prf

    The FQUERY cap and reservation checks abort identically in both ROM
    worlds. HASH exhaustion is also independent of the challenge bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle prf prf_shadow.

Import PackageNotation games.prf prf_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (F : khf).

Lemma prf_rom_query_budget_abort (b : bool) (p q : nat)
    (m : kh_M F) (h : heap) :
  (p <= size (get_heap h (prf_qs_loc F)))%nat ->
  Pr_code (resolve (PRF_rom F p q b)
    (FQUERY, (kh_M F, kh_N F)) m) h = Pr_code fail h.
Proof.
move=> hbudget.
rewrite /PRF_rom /resolve /= coerce_kleisliE Pr_code_get ltnNge hbudget /=.
reflexivity.
Qed.

Lemma prf_rom_query_duplicate_abort (b : bool) (p q : nat)
    (m : kh_M F) (h : heap) :
  m \in get_heap h (prf_qs_loc F) ->
  Pr_code (resolve (PRF_rom F p q b)
    (FQUERY, (kh_M F, kh_N F)) m) h = Pr_code fail h.
Proof.
move=> hdup.
rewrite /PRF_rom /resolve /= coerce_kleisliE Pr_code_get hdup /=.
by case: (_ < p)%nat.
Qed.

Lemma prf_rom_hash_budget_abort (b : bool) (p q : nat)
    (x : hash_input F) (h : heap) :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (PRF_rom F p q b)
    (HASH, (hash_input F, kh_N F)) x) h = Pr_code fail h.
Proof.
move=> hbudget.
rewrite /PRF_rom /resolve /= coerce_kleisliE /rom_charge Pr_code_get ltnNge hbudget /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma prf_rom_query_zero_budget (q : nat) (m : kh_M F) (answer : bool) :
  AdvOf (PRF_rom F 0 q)
    (guard_calls (FQUERY, (kh_M F, kh_N F)) m 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite !Pr_code_get /=.
Qed.

Lemma prf_rom_hash_zero_budget (p : nat) (x : hash_input F) (answer : bool) :
  AdvOf (PRF_rom F p 0)
    (guard_calls (HASH, (hash_input F, kh_N F)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite /rom_charge !Pr_code_get /=.
Qed.

Lemma prf_rom_hash_bit_independent (p q n : nat)
    (x : hash_input F) (answer : bool) :
  AdvOf (PRF_rom F p q)
    (guard_calls (HASH, (hash_input F, kh_N F)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma prf_shadow_hash_bit_independent (p q n : nat)
    (x : hash_input F) (answer : bool) :
  AdvOf (prf_shadow.prf_shadow_game F p q)
    (guard_calls (HASH, (hash_input F, kh_N F)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

End Guards.
