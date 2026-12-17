(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.guard.grind.fxmss

    The FXMSS instances inherit the strong option protocol guards.
    Adding a full counter period leaves the checked input unchanged. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.suf.grind Require Import
  instances encoding.
From Shrincs.internal.ssprove.suf.guard.grind Require Import concrete rom.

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

Lemma fxmss_grind_strong_check_wrap b j t m i pp h :
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc shrincs_thf) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc shrincs_thf (bytes 32))) j =
    Some (t, (m, i)) ->
  Pr_code (resolve (fxmss_grind_strong_game p b)
    (SCHECK, ('nat × (bytes 32 × 'nat), 'bool))
    (j, (m, (i + wots_c_counter_max)%nat))) h = Pr_code (ret false) h.
Proof.
move=> hr hp ht.
exact: (stcrp_option_strong_check_alias shrincs_thf wots_c_grind_class
  (bytes 32) grinding_anchor wots_c_grind_enc wots_c_grind_prp
  wots_c_counter_max p b j t m i m _ pp h hr hp ht
  (wots_c_grind_enc_wrap t m i)).
Qed.

Lemma fxmss_grind_strong_rom_check_wrap b q j t m i pp h :
  get_heap h smtcr.tcr_rev_loc = true ->
  get_heap h (smtcr.tcr_pp_loc shrincs_thf) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc shrincs_thf (bytes 32))) j =
    Some (t, (m, i)) ->
  Pr_code (resolve (fxmss_grind_strong_rom_game p q b)
    (SCHECK, ('nat × (bytes 32 × 'nat), 'bool))
    (j, (m, (i + wots_c_counter_max)%nat))) h = Pr_code (ret false) h.
Proof.
move=> hr hp ht.
exact: (stcrp_option_strong_rom_check_alias shrincs_thf wots_c_grind_class
  (bytes 32) grinding_anchor wots_c_grind_enc wots_c_grind_prp
  wots_c_counter_max b p q j t m i m _ pp h hr hp ht
  (wots_c_grind_enc_wrap t m i)).
Qed.

End Guards.
