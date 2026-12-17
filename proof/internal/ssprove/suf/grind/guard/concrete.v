(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.guard.concrete

    Fixed calls test bit independence, reservation and phase checks.
    Re-encoding the stored input always returns false. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.suf.grind Require Import experiment.
From mathcomp.experimental_reals Require Import distr.

Import PackageNotation stcrp_option stcrp_option_strong.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat).

Lemma stcrp_option_strong_query_no_setup (x : th_T T × Mb) (answer : bool) :
  AdvOf (STCRP_option_strong_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      x 1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma stcrp_option_strong_query_over_budget (x : th_T T × Mb) (answer : bool) :
  AdvOf (STCRP_option_strong_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      x p.+1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma stcrp_option_strong_check_no_setup
    (x : 'nat × (Mb × 'nat)) (answer : bool) :
  AdvOf (STCRP_option_strong_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SCHECK, ('nat × (Mb × 'nat), 'bool)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
case: x => [j [m ctr]].
by rewrite !Pr_code_get /=.
Qed.

Lemma stcrp_option_strong_reveal_no_setup (answer : bool) :
  AdvOf (STCRP_option_strong_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SGETPP, ('unit, th_PP T)) tt 1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma stcrp_option_strong_eval_no_setup (x : th_T T × th_M T) (answer : bool) :
  AdvOf (STCRP_option_strong_game T target_class Mb anchor enc prp cap p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma stcrp_option_strong_query_phase_abort b t m h :
  get_heap h stcr_option_rev_loc = true ->
  Pr_code (resolve
    (STCRP_option_strong_game T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev.
simplify_linking.
case: (target_class t) => //=.
by rewrite Pr_code_get hrev /=.
Qed.

Lemma stcrp_option_strong_query_budget_abort b t m h :
  get_heap h stcr_option_rev_loc = false ->
  (p <= size (get_heap h (stcr_option_tws_loc T)))%N ->
  Pr_code (resolve
    (STCRP_option_strong_game T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev hbudget.
simplify_linking.
case: (target_class t) => //=.
by rewrite Pr_code_get hrev /= Pr_code_get ltnNge hbudget /=.
Qed.

Lemma stcrp_option_strong_query_anchor_abort b t m h :
  anchor t \in get_heap h (stcr_option_tws_loc T) ->
  Pr_code (resolve
    (STCRP_option_strong_game T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hused.
simplify_linking.
case: (target_class t) => //=.
rewrite Pr_code_get.
case: (get_heap h stcr_option_rev_loc) => //=.
rewrite Pr_code_get.
case: (size (get_heap h (stcr_option_tws_loc T)) < p)%N => //=.
by rewrite hused.
Qed.

Lemma stcrp_option_strong_query_after_reveal_phase_abort (t : th_T T) (m : Mb)
    (answer : bool) :
  AdvOf (STCRP_option_strong_game T target_class Mb anchor enc prp cap p)
    (guard_then (SGETPP, ('unit, th_PP T)) tt
      (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      (t, m) erefl answer) = 0%R.
Proof.
apply: guard_then_adv_eq.
simplify_linking.
reflexivity.
Qed.

Lemma stcrp_option_strong_check_seed_abort b j m ctr h :
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc T) = None ->
  Pr_code (resolve
    (STCRP_option_strong_game T target_class Mb anchor enc prp cap p b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h.
Proof.
move=> hr hp; simplify_linking.
by rewrite Pr_code_get hr /= Pr_code_get hp /=.
Qed.

Lemma stcrp_option_strong_check_alias b j t m0 i0 m ctr pp h :
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  enc t m ctr = enc t m0 i0 ->
  Pr_code (resolve
    (STCRP_option_strong_game T target_class Mb anchor enc prp cap p b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret false) h.
Proof.
move=> hr hp ht he; simplify_linking.
rewrite Pr_code_get hr /= Pr_code_get hp /=.
case: b => //.
rewrite Pr_code_get ht he eqxx.
by case: (target_class (enc t m0 i0).1).
Qed.

Lemma stcrp_option_strong_check_collision b j t m0 i0 m ctr pp h :
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  target_class (enc t m0 i0).1 && target_class (enc t m ctr).1 ->
  enc t m ctr != enc t m0 i0 ->
  th_eval T pp (enc t m0 i0).1 (enc t m0 i0).2 =
    th_eval T pp (enc t m ctr).1 (enc t m ctr).2 ->
  Pr_code (resolve
    (STCRP_option_strong_game T target_class Mb anchor enc prp cap p b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret b) h.
Proof.
move=> hr hp ht hc hn he; simplify_linking.
rewrite Pr_code_get hr /= Pr_code_get hp /=.
case: b => //.
by rewrite Pr_code_get ht hc hn he eqxx.
Qed.

End Guards.
