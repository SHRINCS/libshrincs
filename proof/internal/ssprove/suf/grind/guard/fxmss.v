(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.guard.fxmss

    The FXMSS instances inherit the strong option protocol guards. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.suf.grind Require Import
  instances guard.concrete guard.rom.

Import PackageNotation stcrp_option stcrp_option_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (p : nat).

Lemma fxmss_grind_strong_query_no_setup x answer :
  AdvOf (fxmss_grind_strong_game p)
    (guard_calls (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) x 1 answer) = 0%R.
Proof. exact: stcrp_option_strong_query_no_setup. Qed.

Lemma fxmss_grind_strong_query_over_budget x answer :
  AdvOf (fxmss_grind_strong_game p)
    (guard_calls (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) x p.+1 answer) = 0%R.
Proof. exact: stcrp_option_strong_query_over_budget. Qed.

Lemma fxmss_grind_strong_check_no_setup x answer :
  AdvOf (fxmss_grind_strong_game p)
    (guard_calls (SCHECK, ('nat × (bytes 32 × 'nat), 'bool)) x 1 answer) = 0%R.
Proof. exact: stcrp_option_strong_check_no_setup. Qed.

Lemma fxmss_grind_strong_reveal_no_setup answer :
  AdvOf (fxmss_grind_strong_game p)
    (guard_calls (SGETPP, ('unit, th_PP shrincs_thf)) tt 1 answer) = 0%R.
Proof. exact: stcrp_option_strong_reveal_no_setup. Qed.

Lemma fxmss_grind_strong_eval_no_setup x answer :
  AdvOf (fxmss_grind_strong_game p)
    (guard_calls (EVAL, (th_T shrincs_thf × th_M shrincs_thf,
      th_N shrincs_thf)) x 1 answer) = 0%R.
Proof. exact: stcrp_option_strong_eval_no_setup. Qed.

Lemma fxmss_grind_strong_query_phase_abort b t m h :
  get_heap h stcr_option_rev_loc = true ->
  Pr_code (resolve (fxmss_grind_strong_game p b)
    (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) (t, m)) h = Pr_code fail h.
Proof. exact: stcrp_option_strong_query_phase_abort. Qed.

Lemma fxmss_grind_strong_query_budget_abort b t m h :
  get_heap h stcr_option_rev_loc = false ->
  (p <= size (get_heap h (stcr_option_tws_loc shrincs_thf)))%nat ->
  Pr_code (resolve (fxmss_grind_strong_game p b)
    (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) (t, m)) h = Pr_code fail h.
Proof. exact: stcrp_option_strong_query_budget_abort. Qed.

Lemma fxmss_grind_strong_query_after_reveal_phase_abort t m answer :
  AdvOf (fxmss_grind_strong_game p)
    (guard_then (SGETPP, ('unit, th_PP shrincs_thf)) tt
      (SQUERY, (th_T shrincs_thf × bytes 32,
        'option (th_N shrincs_thf × 'nat))) (t, m) erefl answer) = 0%R.
Proof. exact: stcrp_option_strong_query_after_reveal_phase_abort. Qed.

Lemma fxmss_grind_strong_rom_hash_bit_independent q n x answer :
  AdvOf (fxmss_grind_strong_rom_game p q)
    (guard_calls (HASH, (hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R.
Proof. exact: stcrp_option_strong_rom_hash_bit_independent. Qed.

End Guards.
