(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.stcrp_option_rom

    Grinding protocol refusals hold in both worlds. Evaluating CHECK and
    HASH calls share the same budget, tested before the game bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import grind oracle.
Import PackageNotation smtcr stcrp_option stcrp_option_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat).

Lemma stcrp_option_rom_query_class_abort (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap) :
  ~~ C t ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hc; simplify_linking.
by rewrite /query_body (negbTE hc).
Qed.

Lemma stcrp_option_rom_query_phase_abort (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap) :
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hr; simplify_linking.
rewrite /query_body.
case: (C t) => //=.
by rewrite Pr_code_get hr /=.
Qed.

Lemma stcrp_option_rom_query_budget_abort (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap) :
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc T)))%nat ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hr hq; simplify_linking.
rewrite /query_body.
case: (C t) => //=.
by rewrite Pr_code_get hr /= Pr_code_get ltnNge hq /=.
Qed.

Lemma stcrp_option_rom_query_duplicate_abort (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap) :
  get_heap h tcr_rev_loc = false ->
  anchor t \in get_heap h (tcr_tws_loc T) ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hr ht; simplify_linking.
rewrite /query_body.
case: (C t) => //=.
rewrite Pr_code_get hr /= Pr_code_get ht /=.
by case: (_ < p)%nat.
Qed.

Lemma stcrp_option_rom_hash_budget_abort (b : bool) (p q : nat) (x : hash_input T) (h : heap) :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h.
Proof.
move=> hq; simplify_linking.
rewrite /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma stcrp_option_rom_check_phase_abort (b : bool) (p q j : nat) (m : Mb) (ctr : nat) (h : heap) :
  get_heap h tcr_rev_loc = false ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h.
Proof.
move=> hr; simplify_linking.
by rewrite /check_body Pr_code_get hr /=.
Qed.

Lemma stcrp_option_rom_check_seed_abort (b : bool) (p q j : nat) (m : Mb) (ctr : nat) (h : heap) :
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = None ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h.
Proof.
move=> hr hp; simplify_linking.
by rewrite /check_body Pr_code_get hr /= Pr_code_get hp /=.
Qed.

Lemma stcrp_option_rom_check_budget_abort (b : bool) (p q j : nat) (pp : th_PP T) (t : th_T T)
    (m m0 : Mb) (ctr i0 : nat) (h : heap) :
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m0 i0).1 && C (enc t m ctr).1 && (m != m0) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h.
Proof.
move=> hr hp ht he hq; simplify_linking.
rewrite /check_body Pr_code_get hr /= Pr_code_get hp /= Pr_code_get ht he.
rewrite /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma stcrp_option_rom_eval_class_abort (b : bool) (p q : nat) (t : th_T T) (m : th_M T) (h : heap) :
  C t ->
  Pr_code (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hc; simplify_linking.
by rewrite hc /=.
Qed.

Lemma stcrp_option_rom_query_zero_budget (q : nat) (t : th_T T) (m : Mb) (answer : bool) :
  AdvOf (STCRP_option_rom T C Mb anchor enc prp cap 0 q)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m) 1 answer) = 0%R.
Proof.
apply: guard_adv_eq; simplify_linking.
rewrite /query_body.
by case: (C t).
Qed.

Lemma stcrp_option_rom_hash_zero_budget (p : nat) (x : hash_input T) (answer : bool) :
  AdvOf (STCRP_option_rom T C Mb anchor enc prp cap p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq; simplify_linking.
by rewrite /rom_charge !Pr_code_get /=.
Qed.

Lemma stcrp_option_rom_hash_bit_independent (p q n : nat) (x : hash_input T) (answer : bool) :
  AdvOf (STCRP_option_rom T C Mb anchor enc prp cap p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq; simplify_linking.
reflexivity.
Qed.

End Guards.
