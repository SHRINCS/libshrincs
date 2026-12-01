(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.smtcr

    SM-TCR protocol guards for both random-oracle worlds. Hash exhaustion
    is independent of the bit, and EVAL excludes the entire target class. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smtcr.

Import PackageNotation smtcr smtcr_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool).

Lemma smtcr_rom_query_class_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  ~~ C t ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (TQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hc.
simplify_linking.
try rewrite /query_body.
by rewrite (negbTE hc).
Qed.

Lemma smtcr_rom_query_phase_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (TQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev.
simplify_linking.
try rewrite /query_body.
case: (C t) => //=.
by rewrite Pr_code_get hrev /=.
Qed.

Lemma smtcr_rom_query_budget_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc T)))%nat ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (TQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev hbudget.
simplify_linking.
try rewrite /query_body.
case: (C t) => //=.
by rewrite Pr_code_get hrev /= Pr_code_get ltnNge hbudget /=.
Qed.

Lemma smtcr_rom_query_duplicate_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  get_heap h tcr_rev_loc = false ->
  t \in get_heap h (tcr_tws_loc T) ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (TQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev hdup.
simplify_linking.
try rewrite /query_body.
case: (C t) => //=.
rewrite Pr_code_get hrev /= Pr_code_get hdup /=.
by case: (_ < p)%nat.
Qed.

Lemma smtcr_rom_eval_class_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  C t ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hc.
simplify_linking.
try rewrite /query_body.
by rewrite hc /=.
Qed.

Lemma smtcr_rom_hash_budget_abort (b : bool) (p q : nat)
    (x : hash_input T) (h : heap) :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h.
Proof.
move=> hbudget.
simplify_linking.
try rewrite /query_body.
rewrite /rom_charge Pr_code_get ltnNge hbudget /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma smtcr_rom_query_zero_budget (q : nat)
    (t : th_T T) (m : th_M T) (answer : bool) :
  AdvOf (SMTCR_rom T C 0 q)
    (guard_calls (TQUERY, (th_T T × th_M T, th_N T)) (t, m) 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
try rewrite /query_body.
case: (C t) => //=.
Qed.

Lemma smtcr_rom_hash_zero_budget (p : nat)
    (x : hash_input T) (answer : bool) :
  AdvOf (SMTCR_rom T C p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
try rewrite /query_body.
by rewrite /rom_charge !Pr_code_get /=.
Qed.

Lemma smtcr_rom_hash_bit_independent (p q n : nat)
    (x : hash_input T) (answer : bool) :
  AdvOf (SMTCR_rom T C p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
try rewrite /query_body.
reflexivity.
Qed.

Lemma smtcr_rom_check_phase_abort b p q j (m : th_M T) h :
  get_heap h tcr_rev_loc = false ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (CHECK, ('nat × th_M T, 'bool)) (j, m)) h = Pr_code fail h.
Proof.
move=> hr.
rewrite smtcr_check_resolve /check_body Pr_code_get hr /=.
by rewrite Pr_code_sample dlet_null_ext.
Qed.

Lemma smtcr_rom_check_missing b p q j (m : th_M T) h :
  get_heap h tcr_rev_loc = true ->
  getm (get_heap h (tcr_tgts_loc T)) j = None ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (CHECK, ('nat × th_M T, 'bool)) (j, m)) h = Pr_code (ret false) h.
Proof.
move=> hr ht.
by rewrite smtcr_check_resolve /check_body Pr_code_get hr /= Pr_code_get ht.
Qed.

Lemma smtcr_rom_check_budget_abort b p q j (m m0 : th_M T)
    (t : th_T T) h :
  get_heap h tcr_rev_loc = true ->
  getm (get_heap h (tcr_tgts_loc T)) j = Some (t, m0) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (SMTCR_rom T C p q b)
    (CHECK, ('nat × th_M T, 'bool)) (j, m)) h = Pr_code fail h.
Proof.
move=> hr ht hq.
rewrite smtcr_check_resolve /check_body Pr_code_get hr /= Pr_code_get ht.
rewrite /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

End Guards.
