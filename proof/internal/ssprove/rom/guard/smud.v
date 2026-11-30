(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.smud

    SM-UD protocol guards for both random-oracle worlds. Hash exhaustion
    is independent of the bit, and EVAL excludes the entire target class. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud.

Import PackageNotation smud smud_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool).

Lemma smud_rom_query_class_abort (b : bool) (p q : nat)
    (t : th_T T) (h : heap) :
  ~~ C t ->
  Pr_code (resolve (SMUD_rom T C p q b)
    (UQUERY, (th_T T, th_N T)) t) h = Pr_code fail h.
Proof.
move=> hc.
simplify_linking.
by rewrite (negbTE hc).
Qed.

Lemma smud_rom_query_phase_abort (b : bool) (p q : nat)
    (t : th_T T) (h : heap) :
  get_heap h ud_rev_loc = true ->
  Pr_code (resolve (SMUD_rom T C p q b)
    (UQUERY, (th_T T, th_N T)) t) h = Pr_code fail h.
Proof.
move=> hrev.
simplify_linking.
case: (C t) => //=.
by rewrite Pr_code_get hrev /=.
Qed.

Lemma smud_rom_query_budget_abort (b : bool) (p q : nat)
    (t : th_T T) (h : heap) :
  get_heap h ud_rev_loc = false ->
  (p <= size (get_heap h (ud_tws_loc T)))%nat ->
  Pr_code (resolve (SMUD_rom T C p q b)
    (UQUERY, (th_T T, th_N T)) t) h = Pr_code fail h.
Proof.
move=> hrev hbudget.
simplify_linking.
case: (C t) => //=.
by rewrite Pr_code_get hrev /= Pr_code_get ltnNge hbudget /=.
Qed.

Lemma smud_rom_query_duplicate_abort (b : bool) (p q : nat)
    (t : th_T T) (h : heap) :
  get_heap h ud_rev_loc = false ->
  t \in get_heap h (ud_tws_loc T) ->
  Pr_code (resolve (SMUD_rom T C p q b)
    (UQUERY, (th_T T, th_N T)) t) h = Pr_code fail h.
Proof.
move=> hrev hdup.
simplify_linking.
case: (C t) => //=.
rewrite Pr_code_get hrev /= Pr_code_get hdup /=.
by case: (_ < p)%nat.
Qed.

Lemma smud_rom_eval_class_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  C t ->
  Pr_code (resolve (SMUD_rom T C p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hc.
simplify_linking.
by rewrite hc /=.
Qed.

Lemma smud_rom_hash_budget_abort (b : bool) (p q : nat)
    (x : hash_input T) (h : heap) :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (SMUD_rom T C p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h.
Proof.
move=> hbudget.
simplify_linking.
rewrite /rom_charge Pr_code_get ltnNge hbudget /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma smud_rom_query_zero_budget (q : nat)
    (t : th_T T) (answer : bool) :
  AdvOf (SMUD_rom T C 0 q)
    (guard_calls (UQUERY, (th_T T, th_N T)) t 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
case: (C t) => //=.
Qed.

Lemma smud_rom_hash_zero_budget (p : nat)
    (x : hash_input T) (answer : bool) :
  AdvOf (SMUD_rom T C p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite /rom_charge !Pr_code_get /=.
Qed.

Lemma smud_rom_hash_bit_independent (p q n : nat)
    (x : hash_input T) (answer : bool) :
  AdvOf (SMUD_rom T C p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma smud_rom_query_after_reveal (p q : nat)
    (t : th_T T) (answer : bool) :
  AdvOf (SMUD_rom T C p q)
    (guard_then (UGETPP, ('unit, th_PP T)) tt
      (UQUERY, (th_T T, th_N T)) t erefl answer) = 0%R.
Proof.
apply: guard_then_adv_eq.
simplify_linking.
rewrite /get_pp !Pr_code_get /= !bind_assoc.
rewrite !(Pr_code_fst (prog_valid (th_dPP T))).
under eq_dlet.
- move=> pp.
  rewrite !Pr_code_put.
  case: (C t) => /=.
  + rewrite Pr_code_get get_set_heap_eq /= Pr_code_sample dlet_null_ext.
    over.
  + rewrite Pr_code_sample dlet_null_ext.
    over.
under [RHS]eq_dlet.
- move=> pp.
  rewrite !Pr_code_put.
  case: (C t) => /=.
  + rewrite Pr_code_get get_set_heap_eq /= Pr_code_sample dlet_null_ext.
    over.
  + rewrite Pr_code_sample dlet_null_ext.
    over.
reflexivity.
Qed.

End Guards.
