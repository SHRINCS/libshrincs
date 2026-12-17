(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Protocol-abort statement pins

    Reviewed full types and fixed-call adversaries for gate 7.
    The gate checks these statements; it never generates them. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common guard.stcrp_option
  guard.tcrx guard.smtcr games.stateful_rom guard.stateful_rom guard.kots guard.prf
  toolkit.ro_plus toolkit.reprogram_sep guard.reprogram_sep guard.ro_plus
  toolkit.sample_seq guard.sample_seq guard.smpre guard.smud games.static_batch
  games.static_pre_batch guard.static_batch guard.stcrp.
From Shrincs.internal.ssprove.fxmss Require Import guard.public params shape games
  digest.filtered guard.hybrids guard.named guard.experiment.
From mathcomp Require Import reals.
From mathcomp.experimental_reals Require Import distr.
From Shrincs.internal.ssprove.wots Require Import guard.public params scheme games
  hop.intermediates hop.prf hop.ud guard.hybrids.

From Shrincs Require Import games schemes.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Fixpoint pinned_guard_repeat (o : opsig) (x : src o) (n : nat)
    (answer : bool) : raw_code 'bool :=
  match n with
  | 0 => ret answer
  | n'.+1 => _ ← op o ⋅ x ;; pinned_guard_repeat o x n' answer
  end.
Check (@Logic.eq_refl _ _ : @guard_repeat = @pinned_guard_repeat).
Example pinned_guard_run (o : opsig) (x : src o) (n : nat) (answer : bool) :
  resolve (guard_calls o x n answer) RUN tt = pinned_guard_repeat o x n answer.
Proof. simplify_linking. reflexivity. Qed.

Example pinned_guard_then (o0 : opsig) (x0 : src o0) (o1 : opsig)
    (x1 : src o1) (hneq : o0.1 != o1.1) (answer : bool) :
  resolve (guard_then o0 x0 o1 x1 hneq answer) RUN tt =
    (_ ← op o0 ⋅ x0 ;; _ ← op o1 ⋅ x1 ;; ret answer).
Proof. simplify_linking. reflexivity. Qed.

Module Concrete_hash_pins.
Import PackageNotation stcrp_option tcrx smtcr.

Check (Shrincs.internal.ssprove.fxmss.guard.public.grinding_tweak_anchor :
  forall (t : tweak) (d : bytes 32),
  grinding_tweak (grinding_anchor t) d = grinding_tweak t d).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_query_no_setup :
  forall (p : nat) (x : th_T (shrincs_thf) × (bytes 32)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_grind_game p)
    (guard_calls (SQUERY, (th_T (shrincs_thf) × (bytes 32), 'option (th_N (shrincs_thf) × 'nat))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_query_over_budget :
  forall (p : nat) (x : th_T (shrincs_thf) × (bytes 32)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_grind_game p)
    (guard_calls (SQUERY, (th_T (shrincs_thf) × (bytes 32), 'option (th_N (shrincs_thf) × 'nat))) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_check_no_setup :
  forall (p : nat) (x : 'nat × ((bytes 32) × 'nat)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_grind_game p)
    (guard_calls (SCHECK, ('nat × ((bytes 32) × 'nat), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_reveal_no_setup :
  forall (p : nat) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_grind_game p)
    (guard_calls (SGETPP, ('unit, th_PP (shrincs_thf))) tt 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_eval_no_setup :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_grind_game p)
    (guard_calls (EVAL, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_query_phase_abort :
  forall (p : nat) (b : bool) (t : th_T (shrincs_thf)) (m : (bytes 32)) (h : heap),
  get_heap h stcr_option_rev_loc = true ->
  Pr_code (resolve (Shrincs.schemes.fxmss_grind_game p b)
    (SQUERY, (th_T (shrincs_thf) × (bytes 32), 'option (th_N (shrincs_thf) × 'nat))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_query_budget_abort :
  forall (p : nat) (b : bool) (t : th_T (shrincs_thf)) (m : (bytes 32)) (h : heap),
  get_heap h stcr_option_rev_loc = false ->
  (p <= size (get_heap h (stcr_option_tws_loc (shrincs_thf))))%N ->
  Pr_code (resolve (Shrincs.schemes.fxmss_grind_game p b)
    (SQUERY, (th_T (shrincs_thf) × (bytes 32), 'option (th_N (shrincs_thf) × 'nat))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_grind_query_after_reveal_phase_abort :
  forall (p : nat) (t : th_T (shrincs_thf)) (m : (bytes 32))
    (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_grind_game p)
    (guard_then (SGETPP, ('unit, th_PP (shrincs_thf))) tt
      (SQUERY, (th_T (shrincs_thf) × (bytes 32), 'option (th_N (shrincs_thf) × 'nat))) (t, m) erefl answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_query_no_setup :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tcrx_game p)
    (guard_calls (XQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_query_over_budget :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tcrx_game p)
    (guard_calls (XQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_check_no_setup :
  forall (p : nat) (x : 'nat × (th_T (shrincs_thf) × th_M (shrincs_thf))) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tcrx_game p)
    (guard_calls (XCHECK, ('nat × (th_T (shrincs_thf) × th_M (shrincs_thf)), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_reveal_no_setup :
  forall (p : nat) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tcrx_game p)
    (guard_calls (XGETPP, ('unit, th_PP (shrincs_thf))) tt 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_eval_no_setup :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tcrx_game p)
    (guard_calls (EVAL, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_query_phase_abort :
  forall (p : nat) (b : bool) (t : th_T (shrincs_thf)) (m : th_M (shrincs_thf)) (h : heap),
  get_heap h tcrx_rev_loc = true ->
  Pr_code (resolve (Shrincs.schemes.fxmss_tcrx_game p b)
    (XQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_query_budget_abort :
  forall (p : nat) (b : bool) (t : th_T (shrincs_thf)) (m : th_M (shrincs_thf)) (h : heap),
  get_heap h tcrx_rev_loc = false ->
  (p <= size (get_heap h (tcrx_tws_loc (shrincs_thf))))%N ->
  Pr_code (resolve (Shrincs.schemes.fxmss_tcrx_game p b)
    (XQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tcrx_query_after_reveal_phase_abort :
  forall (p : nat) (t : th_T (shrincs_thf)) (m : th_M (shrincs_thf))
    (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tcrx_game p)
    (guard_then (XGETPP, ('unit, th_PP (shrincs_thf))) tt
      (XQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) (t, m) erefl answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_query_no_setup :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tree_game p)
    (guard_calls (TQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_query_over_budget :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tree_game p)
    (guard_calls (TQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_reveal_no_setup :
  forall (p : nat) (x : 'unit) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tree_game p)
    (guard_calls (GETPP, ('unit, th_PP (shrincs_thf))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_eval_no_setup :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tree_game p)
    (guard_calls (EVAL, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_check_no_setup :
  forall (p : nat) (x : 'nat × th_M (shrincs_thf)) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tree_game p)
    (guard_calls (CHECK, ('nat × th_M (shrincs_thf), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_query_phase_abort :
  forall (p : nat) (b : bool) (t : th_T (shrincs_thf)) (m : th_M (shrincs_thf)) (h : heap),
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (Shrincs.schemes.fxmss_tree_game p b)
    (TQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_query_budget_abort :
  forall (p : nat) (b : bool) (t : th_T (shrincs_thf)) (m : th_M (shrincs_thf)) (h : heap),
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc (shrincs_thf))))%N ->
  Pr_code (resolve (Shrincs.schemes.fxmss_tree_game p b)
    (TQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.public.fxmss_tree_query_after_reveal_phase_abort :
  forall (p : nat) (t : th_T (shrincs_thf)) (m : th_M (shrincs_thf))
    (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tree_game p)
    (guard_then (GETPP, ('unit, th_PP (shrincs_thf))) tt
      (TQUERY, (th_T (shrincs_thf) × th_M (shrincs_thf), th_N (shrincs_thf))) (t, m) erefl answer) = 0%R).

End Concrete_hash_pins.

Module Kots_pins.
Import PackageNotation kots.

Check (Shrincs.internal.ssprove.lib.guard.kots.kots_vc_commit_no_setup :
  forall (S : sig_scheme) (sp : SParam S) (m : Msg S) (answer : bool),
  AdvOf (Shrincs.games.kots.KOTS_vc_game S)
    (guard_calls (COMMIT, (SParam S × Msg S, Pk S × 'option (Sig S))) (sp, m) 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.kots.kots_vc_commit_over_budget :
  forall (S : sig_scheme) (sp : SParam S) (m : Msg S) (answer : bool),
  AdvOf (Shrincs.games.kots.KOTS_vc_game S)
    (guard_calls (COMMIT, (SParam S × Msg S, Pk S × 'option (Sig S))) (sp, m) 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.kots.kots_vc_kforge_no_setup :
  forall (S : sig_scheme) (m : Msg S) (sig : Sig S)
    (answer : bool),
  AdvOf (Shrincs.games.kots.KOTS_vc_game S)
    (guard_calls (KFORGE, (Msg S × Sig S, 'bool))
      (m, sig) 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.kots.kots_vc_commit_phase_abort :
  forall (S : sig_scheme) (b : bool) (sp : SParam S)
    (m : Msg S) (pk : Pk S) (h : heap),
  get_heap h (kots_pk_loc S) = Some pk ->
  Pr_code (resolve (Shrincs.games.kots.KOTS_vc_game S b)
    (COMMIT, (SParam S × Msg S, Pk S × 'option (Sig S))) (sp, m)) h =
    Pr_code fail h).

End Kots_pins.

Module Prf_pins.
Import PackageNotation prf.

Check (Shrincs.internal.ssprove.lib.guard.prf.prf_fquery_no_setup :
  forall (K : khf) (hdk : LosslessCode (kh_dK K))
    (hdn : LosslessCode (kh_dN K)) (q : nat) (m : kh_M K) (answer : bool),
  AdvOf (Shrincs.games.prf.PRF_game K q)
    (guard_calls (FQUERY, (kh_M K, kh_N K)) m 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.prf.prf_fquery_repeated_abort :
  forall (K : khf) (q : nat) (m : kh_M K) (answer : bool),
  AdvOf (Shrincs.games.prf.PRF_game K q)
    (guard_calls (FQUERY, (kh_M K, kh_N K)) m q.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.prf.prf_query_budget_abort :
  forall (K : khf) (q : nat) (b : bool)
    (m : kh_M K) (h : heap),
  (q <= size (get_heap h (prf_qs_loc K)))%N ->
  Pr_code (resolve (Shrincs.games.prf.PRF_game K q b)
    (FQUERY, (kh_M K, kh_N K)) m) h = Pr_code fail h).

End Prf_pins.

Module Sampler_pins.
Import PackageNotation.

Check (Shrincs.internal.ssprove.lib.guard.sample_seq.sample_seq_test_no_setup :
  forall (d : dist 'nat) (answer : bool),
  AdvOf (fun _ : bool => Shrincs.internal.ssprove.lib.toolkit.sample_seq.SampleSeqTest.test_pkg d)
    (guard_calls (SampleSeqTest.TEST, ('unit, 'list ('nat))) tt 1 answer) = 0%R).

End Sampler_pins.

Module Smpre_pins.
Import PackageNotation smpre.

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_query_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : th_T T) (answer : bool),
  AdvOf (Shrincs.games.smpre.SMPRE_game T target_class p)
    (guard_calls (PQUERY, (th_T T, th_N T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_query_over_budget :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : th_T T) (answer : bool),
  AdvOf (Shrincs.games.smpre.SMPRE_game T target_class p)
    (guard_calls (PQUERY, (th_T T, th_N T)) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_reveal_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : 'unit) (answer : bool),
  AdvOf (Shrincs.games.smpre.SMPRE_game T target_class p)
    (guard_calls (PGETPP, ('unit, th_PP T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_eval_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.smpre.SMPRE_game T target_class p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : 'nat × th_M T) (answer : bool),
  AdvOf (Shrincs.games.smpre.SMPRE_game T target_class p)
    (guard_calls (PCHECK, ('nat × th_M T, 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_query_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (b : bool) (t : th_T T) (h : heap),
  get_heap h pre_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.smpre.SMPRE_game T target_class p b)
    (PQUERY, (th_T T, th_N T)) t) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_query_budget_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (b : bool) (t : th_T T) (h : heap),
  get_heap h pre_rev_loc = false ->
  (p <= size (get_heap h (pre_tws_loc T)))%N ->
  Pr_code (resolve (Shrincs.games.smpre.SMPRE_game T target_class p b)
    (PQUERY, (th_T T, th_N T)) t) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.smpre.smpre_query_after_reveal_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (t : th_T T)
    (answer : bool),
  AdvOf (Shrincs.games.smpre.SMPRE_game T target_class p)
    (guard_then (PGETPP, ('unit, th_PP T)) tt
      (PQUERY, (th_T T, th_N T)) t erefl answer) = 0%R).

End Smpre_pins.

Module Smtcr_pins.
Import PackageNotation smtcr.

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_query_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.smtcr.SMTCR_game T target_class p)
    (guard_calls (TQUERY, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_query_over_budget :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.smtcr.SMTCR_game T target_class p)
    (guard_calls (TQUERY, (th_T T × th_M T, th_N T)) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_reveal_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : 'unit) (answer : bool),
  AdvOf (Shrincs.games.smtcr.SMTCR_game T target_class p)
    (guard_calls (GETPP, ('unit, th_PP T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_eval_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.smtcr.SMTCR_game T target_class p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (x : 'nat × th_M T) (answer : bool),
  AdvOf (Shrincs.games.smtcr.SMTCR_game T target_class p)
    (guard_calls (CHECK, ('nat × th_M T, 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_query_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (b : bool) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.smtcr.SMTCR_game T target_class p b)
    (TQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_query_budget_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (b : bool) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc T)))%N ->
  Pr_code (resolve (Shrincs.games.smtcr.SMTCR_game T target_class p b)
    (TQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.smtcr.smtcr_query_after_reveal_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (t : th_T T) (m : th_M T)
    (answer : bool),
  AdvOf (Shrincs.games.smtcr.SMTCR_game T target_class p)
    (guard_then (GETPP, ('unit, th_PP T)) tt
      (TQUERY, (th_T T × th_M T, th_N T)) (t, m) erefl answer) = 0%R).

End Smtcr_pins.

Module Smud_pins.
Import PackageNotation smud.

Check (Shrincs.internal.ssprove.lib.guard.smud.smud_uquery_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
    (hdpp : LosslessCode (th_dPP T)) (hdm : LosslessCode (th_dM T))
    (hdn : LosslessCode (th_dN T)) (p : nat) (t : th_T T) (answer : bool),
  AdvOf (Shrincs.games.smud.SMUD_game T target_class p)
    (guard_calls (UQUERY, (th_T T, th_N T)) t 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smud.smud_uquery_repeated_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (t : th_T T) (answer : bool),
  AdvOf (Shrincs.games.smud.SMUD_game T target_class p)
    (guard_calls (UQUERY, (th_T T, th_N T)) t p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.smud.smud_query_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (b : bool) (p : nat) (t : th_T T) (h : heap),
  get_heap h ud_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.smud.SMUD_game T target_class p b)
    (UQUERY, (th_T T, th_N T)) t) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.smud.smud_query_budget_abort :
  forall (T : thf) (target_class : th_T T -> bool) (b : bool) (p : nat) (t : th_T T) (h : heap),
  get_heap h ud_rev_loc = false ->
  (p <= size (get_heap h (ud_tws_loc T)))%N ->
  Pr_code (resolve (Shrincs.games.smud.SMUD_game T target_class p b)
    (UQUERY, (th_T T, th_N T)) t) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.smud.smud_query_after_reveal_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat) (t : th_T T)
    (answer : bool),
  AdvOf (Shrincs.games.smud.SMUD_game T target_class p)
    (guard_then (UGETPP, ('unit, th_PP T)) tt
      (UQUERY, (th_T T, th_N T)) t erefl answer) = 0%R).

End Smud_pins.

Module Static_batch_pins.
Import PackageNotation.

Check (Shrincs.internal.ssprove.lib.guard.static_batch.batch_ud_gen_invalid_pin :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (answer : bool),
  target_class pin.1 ->
  AdvOf (Shrincs.internal.ssprove.lib.games.static_batch.G_batch_ud T target_class p pin ts)
    (guard_calls (batch_gen, ('unit, batch_output T)) tt 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.static_batch.batch_ud_gen_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (b : bool) (h : heap),
  get_heap h batch_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.lib.games.static_batch.G_batch_ud T target_class p pin ts b)
    (batch_gen, ('unit, batch_output T)) tt) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.static_batch.batch_pre_gen_invalid_pin :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (answer : bool),
  target_class pin.1 ->
  AdvOf (Shrincs.internal.ssprove.lib.games.static_pre_batch.G_batch_pre T target_class p pin ts)
    (guard_calls (batch_gen, ('unit, batch_output T)) tt 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.static_batch.batch_pre_gen_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (b : bool) (h : heap),
  get_heap h batch_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.lib.games.static_pre_batch.G_batch_pre T target_class p pin ts b)
    (batch_gen, ('unit, batch_output T)) tt) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.static_batch.batch_pre_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (x : 'nat × th_M T) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.static_pre_batch.G_batch_pre T target_class p pin ts)
    (guard_calls (batch_check, ('nat × th_M T, 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.static_batch.batch_ud_gen_twice_null :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (b answer : bool),
  Pr_code (code_link (guard_repeat (batch_gen, ('unit, batch_output T)) tt 2 answer)
    (Shrincs.internal.ssprove.lib.games.static_batch.G_batch_ud T target_class p pin ts b))
    empty_heap = distr.dnull).

Check (Shrincs.internal.ssprove.lib.guard.static_batch.batch_ud_gen_twice :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
  (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.static_batch.G_batch_ud T target_class p pin ts)
    (guard_calls (batch_gen, ('unit, batch_output T)) tt 2 answer) = 0%R).

End Static_batch_pins.

Module Grinding_pins.
Import PackageNotation stcrp.

Check (Shrincs.internal.ssprove.lib.guard.stcrp.stcrp_query_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (p : nat) (x : th_T T × Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp.STCRP_game T target_class Mb enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, th_N T × 'nat)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp.stcrp_query_over_budget :
  forall (T : thf) (target_class : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (p : nat) (x : th_T T × Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp.STCRP_game T target_class Mb enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, th_N T × 'nat)) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp.stcrp_reveal_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (p : nat) (x : 'unit) (answer : bool),
  AdvOf (Shrincs.games.stcrp.STCRP_game T target_class Mb enc prp cap p)
    (guard_calls (SGETPP, ('unit, th_PP T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp.stcrp_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (p : nat) (x : 'nat × (Mb × 'nat)) (answer : bool),
  AdvOf (Shrincs.games.stcrp.STCRP_game T target_class Mb enc prp cap p)
    (guard_calls (SCHECK, ('nat × (Mb × 'nat), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp.stcrp_query_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (p : nat) (b : bool) (t : th_T T) (m : Mb) (h : heap),
  get_heap h stcr_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.stcrp.STCRP_game T target_class Mb enc prp cap p b)
    (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.stcrp.stcrp_query_budget_abort :
  forall (T : thf) (target_class : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (p : nat) (b : bool) (t : th_T T) (m : Mb) (h : heap),
  get_heap h stcr_rev_loc = false ->
  (p <= size (get_heap h (stcr_tws_loc T)))%N ->
  Pr_code (resolve (Shrincs.games.stcrp.STCRP_game T target_class Mb enc prp cap p b)
    (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.stcrp.stcrp_query_after_reveal_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (p : nat) (t : th_T T) (m : Mb)
    (answer : bool),
  AdvOf (Shrincs.games.stcrp.STCRP_game T target_class Mb enc prp cap p)
    (guard_then (SGETPP, ('unit, th_PP T)) tt
      (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m) erefl answer) = 0%R).

End Grinding_pins.

Module Optional_grinding_pins.
Import PackageNotation stcrp_option.

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_query_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (x : th_T T × Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_query_over_budget :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (x : th_T T × Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (x : 'nat × (Mb × 'nat)) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SCHECK, ('nat × (Mb × 'nat), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_reveal_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p)
    (guard_calls (SGETPP, ('unit, th_PP T)) tt 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_eval_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_query_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (b : bool) (t : th_T T) (m : Mb) (h : heap),
  get_heap h stcr_option_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_query_budget_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (b : bool) (t : th_T T) (m : Mb) (h : heap),
  get_heap h stcr_option_rev_loc = false ->
  (p <= size (get_heap h (stcr_option_tws_loc T)))%N ->
  Pr_code (resolve (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_query_after_reveal_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (t : th_T T) (m : Mb)
    (answer : bool),
  AdvOf (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p)
    (guard_then (SGETPP, ('unit, th_PP T)) tt
      (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m) erefl answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.stcrp_option.stcrp_option_query_anchor_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat) (b : bool) (t : th_T T) (m : Mb) (h : heap),
  anchor t \in get_heap h (stcr_option_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.stcrp_option.STCRP_option_game T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

End Optional_grinding_pins.

Module Paired_tweak_pins.
Import PackageNotation tcrx.

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_query_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.tcrx.TCRX_game T target_class partner p)
    (guard_calls (XQUERY, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_query_over_budget :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.tcrx.TCRX_game T target_class partner p)
    (guard_calls (XQUERY, (th_T T × th_M T, th_N T)) x p.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (x : 'nat × (th_T T × th_M T)) (answer : bool),
  AdvOf (Shrincs.games.tcrx.TCRX_game T target_class partner p)
    (guard_calls (XCHECK, ('nat × (th_T T × th_M T), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_reveal_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (answer : bool),
  AdvOf (Shrincs.games.tcrx.TCRX_game T target_class partner p)
    (guard_calls (XGETPP, ('unit, th_PP T)) tt 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_eval_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.tcrx.TCRX_game T target_class partner p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_query_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (b : bool) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.tcrx.TCRX_game T target_class partner p b)
    (XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_query_budget_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (b : bool) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx_rev_loc = false ->
  (p <= size (get_heap h (tcrx_tws_loc T)))%N ->
  Pr_code (resolve (Shrincs.games.tcrx.TCRX_game T target_class partner p b)
    (XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.tcrx.tcrx_query_after_reveal_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat) (t : th_T T) (m : th_M T)
    (answer : bool),
  AdvOf (Shrincs.games.tcrx.TCRX_game T target_class partner p)
    (guard_then (XGETPP, ('unit, th_PP T)) tt
      (XQUERY, (th_T T × th_M T, th_N T)) (t, m) erefl answer) = 0%R).

End Paired_tweak_pins.

Module Wots_hybrid_pins.
Import PackageNotation.

Check (Shrincs.internal.ssprove.wots.guard.hybrids.sampledkey_commit_no_setup :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.games.G_forge_sampledkey P)
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.sampledkey_commit_over_budget :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.games.G_forge_sampledkey P)
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.sampledkey_forge_no_setup :
  forall (P : wc_params) (x : Msg (shrincs_wots_scheme P) × Sig (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.games.G_forge_sampledkey P)
    (guard_calls (KFORGE, (Msg (shrincs_wots_scheme P) ×
      Sig (shrincs_wots_scheme P), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.uniformchains_commit_no_setup :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P)
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.uniformchains_commit_over_budget :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P)
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.uniformchains_forge_no_setup :
  forall (P : wc_params) (x : Msg (shrincs_wots_scheme P) × Sig (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P)
    (guard_calls (KFORGE, (Msg (shrincs_wots_scheme P) ×
      Sig (shrincs_wots_scheme P), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.keyed_commit_no_setup :
  forall (P : wc_params) (K : choice_type) (PRF : wcp_PP P -> wc_adrs P -> K -> wcp_N P)
    (dK : dist K)
    (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.hop.prf.G_forge_keyed P K PRF dK)
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.keyed_commit_over_budget :
  forall (P : wc_params) (K : choice_type) (PRF : wcp_PP P -> wc_adrs P -> K -> wcp_N P)
    (dK : dist K)
    (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.hop.prf.G_forge_keyed P K PRF dK)
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.keyed_forge_no_setup :
  forall (P : wc_params) (K : choice_type) (PRF : wcp_PP P -> wc_adrs P -> K -> wcp_N P)
    (dK : dist K)
    (x : Msg (shrincs_wots_scheme P) × Sig (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.hop.prf.G_forge_keyed P K PRF dK)
    (guard_calls (KFORGE, (Msg (shrincs_wots_scheme P) ×
      Sig (shrincs_wots_scheme P), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.ud_hybrid_forge_no_setup :
  forall (P : wc_params) (s : nat)
    (x : Msg (shrincs_wots_scheme P) × Sig (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.wots.hop.ud.HGw P s)
    (guard_calls (KFORGE, (Msg (shrincs_wots_scheme P) ×
      Sig (shrincs_wots_scheme P), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.grind_commit_no_setup :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_grind P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.grind_commit_over_budget :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_grind P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.grind_forge_no_setup :
  forall (P : wc_params) (x : Msg (shrincs_wots_scheme P) × Sig (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_grind P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (KFORGE, (Msg (shrincs_wots_scheme P) ×
      Sig (shrincs_wots_scheme P), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.compress_commit_no_setup :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_compress P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.compress_commit_over_budget :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_compress P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.compress_forge_no_setup :
  forall (P : wc_params) (x : Msg (shrincs_wots_scheme P) × Sig (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_compress P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (KFORGE, (Msg (shrincs_wots_scheme P) ×
      Sig (shrincs_wots_scheme P), 'bool)) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.chain_commit_no_setup :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_chain P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.chain_commit_over_budget :
  forall (P : wc_params) (x : SParam (shrincs_wots_scheme P) × Msg (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_chain P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (COMMIT, (SParam (shrincs_wots_scheme P) ×
      Msg (shrincs_wots_scheme P), Pk (shrincs_wots_scheme P) ×
      'option (Sig (shrincs_wots_scheme P)))) x 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.hybrids.chain_forge_no_setup :
  forall (P : wc_params) (x : Msg (shrincs_wots_scheme P) × Sig (shrincs_wots_scheme P))
    (answer : bool),
  AdvOf ((fun b => if b then Shrincs.internal.ssprove.wots.hop.intermediates.G_post_chain P else Shrincs.internal.ssprove.wots.games.G_forge_uniformchains P false))
    (guard_calls (KFORGE, (Msg (shrincs_wots_scheme P) ×
      Sig (shrincs_wots_scheme P), 'bool)) x 1 answer) = 0%R).

End Wots_hybrid_pins.

Module Concrete_kots_pins.
Import PackageNotation kots.

Check (Shrincs.internal.ssprove.wots.guard.public.wots_c_kots_vc_commit_no_setup :
  forall (node_height : spec.UInt8) (node_index : spec.UInt64)
  (tree_balanced : bool) (tree_depth : spec.UInt8) (sp : SParam (wots_c_scheme node_height node_index tree_balanced tree_depth)) (m : Msg (wots_c_scheme node_height node_index tree_balanced tree_depth)) (answer : bool),
  AdvOf (Shrincs.schemes.wots_c_kots_game node_height node_index tree_balanced tree_depth)
    (guard_calls (COMMIT, (SParam (wots_c_scheme node_height node_index tree_balanced tree_depth) × Msg (wots_c_scheme node_height node_index tree_balanced tree_depth), Pk (wots_c_scheme node_height node_index tree_balanced tree_depth) × 'option (Sig (wots_c_scheme node_height node_index tree_balanced tree_depth)))) (sp, m) 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.public.wots_c_kots_vc_commit_over_budget :
  forall (node_height : spec.UInt8) (node_index : spec.UInt64)
  (tree_balanced : bool) (tree_depth : spec.UInt8) (sp : SParam (wots_c_scheme node_height node_index tree_balanced tree_depth)) (m : Msg (wots_c_scheme node_height node_index tree_balanced tree_depth)) (answer : bool),
  AdvOf (Shrincs.schemes.wots_c_kots_game node_height node_index tree_balanced tree_depth)
    (guard_calls (COMMIT, (SParam (wots_c_scheme node_height node_index tree_balanced tree_depth) × Msg (wots_c_scheme node_height node_index tree_balanced tree_depth), Pk (wots_c_scheme node_height node_index tree_balanced tree_depth) × 'option (Sig (wots_c_scheme node_height node_index tree_balanced tree_depth)))) (sp, m) 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.public.wots_c_kots_vc_kforge_no_setup :
  forall (node_height : spec.UInt8) (node_index : spec.UInt64)
  (tree_balanced : bool) (tree_depth : spec.UInt8) (m : Msg (wots_c_scheme node_height node_index tree_balanced tree_depth)) (sig : Sig (wots_c_scheme node_height node_index tree_balanced tree_depth))
    (answer : bool),
  AdvOf (Shrincs.schemes.wots_c_kots_game node_height node_index tree_balanced tree_depth)
    (guard_calls (KFORGE, (Msg (wots_c_scheme node_height node_index tree_balanced tree_depth) × Sig (wots_c_scheme node_height node_index tree_balanced tree_depth), 'bool))
      (m, sig) 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.wots.guard.public.wots_c_kots_vc_commit_phase_abort :
  forall (node_height : spec.UInt8) (node_index : spec.UInt64)
  (tree_balanced : bool) (tree_depth : spec.UInt8) (b : bool) (sp : SParam (wots_c_scheme node_height node_index tree_balanced tree_depth))
    (m : Msg (wots_c_scheme node_height node_index tree_balanced tree_depth)) (pk : Pk (wots_c_scheme node_height node_index tree_balanced tree_depth)) (h : heap),
  get_heap h (kots_pk_loc (wots_c_scheme node_height node_index tree_balanced tree_depth)) = Some pk ->
  Pr_code (resolve (Shrincs.schemes.wots_c_kots_game node_height node_index tree_balanced tree_depth b)
    (COMMIT, (SParam (wots_c_scheme node_height node_index tree_balanced tree_depth) × Msg (wots_c_scheme node_height node_index tree_balanced tree_depth), Pk (wots_c_scheme node_height node_index tree_balanced tree_depth) × 'option (Sig (wots_c_scheme node_height node_index tree_balanced tree_depth)))) (sp, m)) h =
    Pr_code fail h).

End Concrete_kots_pins.

Module Guard_adversary_pins.

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_repeat_valid :
  forall (o : opsig) (x : src o) (n : nat) (answer : bool),
         ValidCode emptym [fmap o] (guard_repeat o x n answer)).

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_calls_disj :
  forall (o : opsig) (x : src o) (n : nat) (answer : bool) (G : nom_package),
         disj (guard_calls o x n answer : nom_package) G).

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_adv_eq :
  forall (G0 G1 : nom_package) (o : opsig) (x : src o) (n : nat) (answer : bool),
         Pr_code (code_link (guard_repeat o x n answer) G0) empty_heap =
         Pr_code (code_link (guard_repeat o x n answer) G1) empty_heap
         -> Adv G0 G1 (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_repeat_link_eq :
  forall (G0 G1 : raw_package) (o : opsig) (x : src o) (n : nat) (answer : bool),
         resolve G0 o x = resolve G1 o x
         -> code_link (guard_repeat o x n answer) G0 = code_link (guard_repeat o x n answer) G1).

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_adv_oracle_eq :
  forall (G0 G1 : nom_package) (o : opsig) (x : src o) (n : nat) (answer : bool),
         resolve G0 o x = resolve G1 o x -> Adv G0 G1 (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_adv_fst_eq :
  forall (G0 G1 : nom_package) (o : opsig) (x : src o) (n : nat) (answer : bool),
         dfst (Pr_code (code_link (guard_repeat o x n answer) G0) empty_heap) =
         dfst (Pr_code (code_link (guard_repeat o x n answer) G1) empty_heap)
         -> Adv G0 G1 (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_then_disj :
  forall (o0 : opsig) (x0 : src o0) (o1 : opsig) (x1 : src o1) (hneq : o0.1 != o1.1)
         (answer : bool) (G : nom_package), disj (guard_then o0 x0 o1 x1 hneq answer : nom_package) G).

Check (@Shrincs.internal.ssprove.lib.guard.common.guard_then_adv_eq :
  forall (G0 G1 : nom_package) (o0 : opsig) (x0 : src o0) (o1 : opsig)
         (x1 : src o1) (hneq : o0.1 != o1.1) (answer : bool),
         Pr_code (resolve G0 o0 x0 ;;
                  resolve G0 o1 x1 ;;
                  ret answer) empty_heap =
         Pr_code (resolve G1 o0 x0 ;;
                  resolve G1 o1 x1 ;;
                  ret answer) empty_heap
         -> Adv G0 G1 (guard_then o0 x0 o1 x1 hneq answer) = 0%R).

End Guard_adversary_pins.

Module Stateful_experiment_pins.

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_gen_no_setup :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (sp : stateful_rom.sf_Setup S0) (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.GEN, (stateful_rom.sf_Setup S0, stateful_rom.sf_Pk S0)) sp 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_gen_over_budget :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (sp : stateful_rom.sf_Setup S0) (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.GEN, (stateful_rom.sf_Setup S0, stateful_rom.sf_Pk S0)) sp 2 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_sign_no_setup :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (cm : stateful_rom.sf_Msg S0) (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.SIGN, (stateful_rom.sf_Msg S0, 'option (stateful_rom.sf_Sig S0))) cm 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_sign_repeated_no_setup :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (cm : stateful_rom.sf_Msg S0) (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.SIGN, (stateful_rom.sf_Msg S0, 'option (stateful_rom.sf_Sig S0))) cm q_s.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_hash_no_setup :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (x : stateful_rom.sf_Hin S0) (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.HASH, (stateful_rom.sf_Hin S0, 'option (stateful_rom.sf_Hout S0))) x 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_hash_over_budget :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (x : stateful_rom.sf_Hin S0) (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.HASH, (stateful_rom.sf_Hin S0, 'option (stateful_rom.sf_Hout S0))) x q_h.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_forge_no_setup :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (candidate :
                                                           stateful_rom.sf_Msg S0 ×
                                                           stateful_rom.sf_Sig S0)
         (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.FORGE, (stateful_rom.sf_Msg S0 × stateful_rom.sf_Sig S0, 'bool)) candidate 1
              answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_terminal_no_key :
  forall (S : stateful_rom.stateful_rom_scheme) (bit : bool) (candidate : stateful_rom.sf_Msg S × stateful_rom.sf_Sig S)
         (T : choiceType) (k : bool -> raw_code T) (h : heap),
         get_heap h (stateful_rom.sf_st_loc S) = None
         -> Pr_code (x ← stateful_rom.forge_body S bit candidate ;;
                    k x) h = dnull).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_forge_repeated_no_setup :
  forall (S0 : stateful_rom.stateful_rom_scheme) (q_s q_h : nat) (candidate :
                                                           stateful_rom.sf_Msg S0 ×
                                                           stateful_rom.sf_Sig S0)
         (answer : bool),
         AdvOf (Shrincs.games.stateful_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (stateful_rom.FORGE, (stateful_rom.sf_Msg S0 × stateful_rom.sf_Sig S0, 'bool)) candidate 2
              answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_sign_budget_abort :
  forall (S : stateful_rom.stateful_rom_scheme) (q_s : nat) (cm : stateful_rom.sf_Msg S)
         (h : heap) (st : stateful_rom.sf_Sk S × stateful_rom.sf_Pk S),
         get_heap h (stateful_rom.sf_st_loc S) = Some st
         -> get_heap h stateful_rom.sf_done_loc = false
           -> q_s <= get_heap h stateful_rom.sf_scnt_loc
             -> Pr_code (stateful_rom.sign_body S q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_hash_budget_abort :
  forall (S : stateful_rom.stateful_rom_scheme) (q_h : nat) (x : stateful_rom.sf_Hin S)
         (h : heap) (st : stateful_rom.sf_Sk S × stateful_rom.sf_Pk S),
         get_heap h (stateful_rom.sf_st_loc S) = Some st
         -> get_heap h stateful_rom.sf_done_loc = false
           -> q_h <= get_heap h stateful_rom.sf_hcnt_loc
             -> Pr_code (stateful_rom.hash_body S q_h x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_forge_budget_abort :
  forall (S : stateful_rom.stateful_rom_scheme) (bit : bool) (candidate : stateful_rom.sf_Msg S × stateful_rom.sf_Sig S)
         (h : heap) (st : stateful_rom.sf_Sk S × stateful_rom.sf_Pk S),
         get_heap h (stateful_rom.sf_st_loc S) = Some st
         -> get_heap h stateful_rom.sf_done_loc = true
           -> Pr_code (stateful_rom.forge_body S bit candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_gen_invalid :
  forall (S : stateful_rom.stateful_rom_scheme) (sp : stateful_rom.sf_Setup S),
         ~~ stateful_rom.sf_setup_valid S sp -> stateful_rom.gen_body S sp = fail).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_gen_twice_abort :
  forall (S : stateful_rom.stateful_rom_scheme) (sp : stateful_rom.sf_Setup S) (h : heap)
         (st : stateful_rom.sf_Sk S × stateful_rom.sf_Pk S),
         get_heap h (stateful_rom.sf_st_loc S) = Some st
         -> Pr_code (stateful_rom.gen_body S sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_sign_no_key :
  forall (S : stateful_rom.stateful_rom_scheme) (q_s : nat) (cm : stateful_rom.sf_Msg S) (h : heap),
         get_heap h (stateful_rom.sf_st_loc S) = None
         -> Pr_code (stateful_rom.sign_body S q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_hash_only :
  forall (S : stateful_rom.stateful_rom_scheme) (q_s q_h : nat)
    (x : stateful_rom.sf_Hin S) (n : nat) (answer : bool),
  AdvOf (Shrincs.games.stateful_rom.EUCMA_game S q_s q_h)
    (guard_calls (stateful_rom.HASH, (stateful_rom.sf_Hin S, 'option (stateful_rom.sf_Hout S))) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_gen_after_forge :
  forall (S : stateful_rom.stateful_rom_scheme) (sp : stateful_rom.sf_Setup S) (h : heap),
         get_heap h stateful_rom.sf_done_loc = true -> Pr_code (stateful_rom.gen_body S sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_sign_after_forge :
  forall (S : stateful_rom.stateful_rom_scheme) (q_s : nat) (cm : stateful_rom.sf_Msg S) (h : heap),
         get_heap h stateful_rom.sf_done_loc = true
         -> Pr_code (stateful_rom.sign_body S q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_hash_after_forge :
  forall (S : stateful_rom.stateful_rom_scheme) (q_h : nat) (x : stateful_rom.sf_Hin S) (h : heap),
         get_heap h stateful_rom.sf_done_loc = true -> Pr_code (stateful_rom.hash_body S q_h x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.stateful_rom.sf_forge_after_forge :
  forall (S : stateful_rom.stateful_rom_scheme) (b : bool) (candidate : stateful_rom.sf_Msg S × stateful_rom.sf_Sig S)
         (h : heap),
         get_heap h stateful_rom.sf_done_loc = true
         -> Pr_code (stateful_rom.forge_body S b candidate) h = Pr_code fail h).

End Stateful_experiment_pins.

Module Separated_reprogramming_pins.

Check (@Shrincs.internal.ssprove.lib.guard.reprogram_sep.ro_sep_query_no_setup :
  forall (Pfx X R0 I : choice_type) (sep : X -> I) (dPfx : dist Pfx) (dR : dist R0)
         (qh : nat) (x : Pfx × X) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.reprogram_sep.RO_repro_sep Pfx X R0 I sep dPfx dR qh)
           (guard_calls (QUERY, (Pfx × X, R0)) x 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.reprogram_sep.ro_sep_query_over_budget :
  forall (Pfx X R0 I : choice_type) (sep : X -> I) (dPfx : dist Pfx) (dR : dist R0)
         (qh : nat) (x : Pfx × X) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.reprogram_sep.RO_repro_sep Pfx X R0 I sep dPfx dR qh)
           (guard_calls (QUERY, (Pfx × X, R0)) x qh.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.reprogram_sep.ro_sep_repro_no_setup :
  forall (Pfx X R0 I : choice_type) (sep : X -> I) (dPfx : dist Pfx) (dR : dist R0)
         (qh : nat) (x : X) (answer : bool),
         LosslessCode dR
         -> AdvOf (Shrincs.internal.ssprove.lib.toolkit.reprogram_sep.RO_repro_sep Pfx X R0 I sep dPfx dR qh)
             (guard_calls (REPRO, (X, Pfx)) x 1 answer) =
           0%R).

Check (@Shrincs.internal.ssprove.lib.guard.reprogram_sep.ro_sep_repro_over_budget :
  forall (Pfx X R0 I : choice_type) (sep : X -> I) (dPfx : dist Pfx) (dR : dist R0)
         (qh : nat) (x : X) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.reprogram_sep.RO_repro_sep Pfx X R0 I sep dPfx dR qh)
           (guard_calls (REPRO, (X, Pfx)) x 2 answer) =
         0%R).

End Separated_reprogramming_pins.

Module Reprogramming_pins.

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.guard_resolve_repro :
  forall (Pfx X R : choice_type) (dPfx : dist Pfx) (dR : dist R) (qh qp : nat) (b : bool) (x : X),
         resolve (Shrincs.internal.ssprove.lib.toolkit.ro_plus.RO_repro Pfx X R dPfx dR qh qp b) (REPRO, (X, Pfx)) x =
         (rc ← get ro_rcnt_loc ;;
          #assert rc < qp ;;
          #put ro_rcnt_loc := rc.+1 ;;
          r ← dPfx ;;
          (if b
           then
            m ← get ro_map_loc Pfx X R ;;
           y ← dR ;;
           #put ro_map_loc Pfx X R := setm m (r, x) y ;;
           ret r
           else ret r))).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_repro_exhausted :
  forall (Pfx X R0 : choice_type) (dPfx : dist Pfx) (dR : dist R0) (qh qp : nat)
         (b : bool) (x : X) (answer : bool) (n : nat) (h : heap),
         qp <= get_heap h ro_rcnt_loc + n
         -> Pr_code
             (code_link (guard_repeat (REPRO, (X, Pfx)) x n.+1 answer)
                (Shrincs.internal.ssprove.lib.toolkit.ro_plus.RO_repro Pfx X R0 dPfx dR qh qp b))
             h =
           dnull).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_repro_over_budget :
  forall (Pfx X R0 : choice_type) (dPfx : dist Pfx) (dR : dist R0) (qh qp : nat)
         (x : X) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.RO_repro Pfx X R0 dPfx dR qh qp)
           (guard_calls (REPRO, (X, Pfx)) x qp.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_query_no_setup :
  forall (Pfx X R0 : choice_type) (dPfx : dist Pfx) (dR : dist R0) (qh qp : nat)
         (x : Pfx × X) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.RO_repro Pfx X R0 dPfx dR qh qp)
           (guard_calls (QUERY, (Pfx × X, R0)) x 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_query_over_budget :
  forall (Pfx X R0 : choice_type) (dPfx : dist Pfx) (dR : dist R0) (qh qp : nat)
         (x : Pfx × X) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.RO_repro Pfx X R0 dPfx dR qh qp)
           (guard_calls (QUERY, (Pfx × X, R0)) x qh.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_repro_no_setup :
  forall (Pfx X R0 : choice_type) (dPfx : dist Pfx) (dR : dist R0) (qh qp : nat)
         (x : X) (answer : bool),
         LosslessCode dR
         -> AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.RO_repro Pfx X R0 dPfx dR qh qp)
             (guard_calls (REPRO, (X, Pfx)) x 1 answer) =
           0%R).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_test_query_no_setup :
  forall (x : 'fin 3 × 'nat) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.ROPlusTest.test_game)
           (guard_calls (QUERY, ('fin 3 × 'nat, 'bool)) x 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_test_query_over_budget :
  forall (x : 'fin 3 × 'nat) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.ROPlusTest.test_game)
           (guard_calls (QUERY, ('fin 3 × 'nat, 'bool)) x 6 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_test_repro_no_setup :
  forall (x : nat) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.ROPlusTest.test_game)
           (guard_calls (REPRO, ('nat, 'fin 3)) x 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.ro_plus.ro_test_repro_over_budget :
  forall (x : nat) (answer : bool),
         AdvOf (Shrincs.internal.ssprove.lib.toolkit.ro_plus.ROPlusTest.test_game)
           (guard_calls (REPRO, ('nat, 'fin 3)) x 2 answer) =
         0%R).

End Reprogramming_pins.

Module Fxmss_hybrid_pins.

(* ------------------------------------------------------------------ *)
(** ** Generic leaf hybrids *)

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.hybrids.g_forge_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (random_keys random_r preassigned : bool) (keep : shrincs_fxmss_keep)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge P Q random_keys random_r preassigned keep bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

(* ------------------------------------------------------------------ *)
(** ** Named leaf hybrids *)

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_keyed_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_keyed P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_sampledkey_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_sampledkey P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_randomized_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.games.G_forge_randomized P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_filtered_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_keep)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_filtered P Q keep bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_digest_filtered_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_digest_filtered P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_known_anchor_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_known_anchor P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_matching_leaf_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_matching_leaf P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit) (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.named.g_forge_reject_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.filtered.G_forge_reject P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

End Fxmss_hybrid_pins.

Module Concrete_experiment_pins.

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_gen_no_setup :
  forall (q_s q_h : nat) (sp : stateful_rom.sf_Setup fxmss_sf_scheme) (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls (stateful_rom.GEN, (stateful_rom.sf_Setup fxmss_sf_scheme, stateful_rom.sf_Pk fxmss_sf_scheme))
              sp 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_gen_over_budget :
  forall (q_s q_h : nat) (sp : stateful_rom.sf_Setup fxmss_sf_scheme) (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls (stateful_rom.GEN, (stateful_rom.sf_Setup fxmss_sf_scheme, stateful_rom.sf_Pk fxmss_sf_scheme))
              sp 2 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_sign_no_setup :
  forall (q_s q_h : nat) (cm : stateful_rom.sf_Msg fxmss_sf_scheme) (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls
              (stateful_rom.SIGN, (stateful_rom.sf_Msg fxmss_sf_scheme, 'option (stateful_rom.sf_Sig fxmss_sf_scheme)))
              cm 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_sign_repeated_no_setup :
  forall (q_s q_h : nat) (cm : stateful_rom.sf_Msg fxmss_sf_scheme) (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls
              (stateful_rom.SIGN, (stateful_rom.sf_Msg fxmss_sf_scheme, 'option (stateful_rom.sf_Sig fxmss_sf_scheme)))
              cm q_s.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_hash_no_setup :
  forall (q_s q_h : nat) (x : stateful_rom.sf_Hin fxmss_sf_scheme) (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls
              (stateful_rom.HASH, (stateful_rom.sf_Hin fxmss_sf_scheme, 'option (stateful_rom.sf_Hout fxmss_sf_scheme)))
              x 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_hash_over_budget :
  forall (q_s q_h : nat) (x : stateful_rom.sf_Hin fxmss_sf_scheme) (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls
              (stateful_rom.HASH, (stateful_rom.sf_Hin fxmss_sf_scheme, 'option (stateful_rom.sf_Hout fxmss_sf_scheme)))
              x q_h.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_forge_no_setup :
  forall (q_s q_h : nat) (candidate : stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme)
         (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls
              (stateful_rom.FORGE, (stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme, 'bool))
              candidate 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_terminal_no_key :
  forall (bit : bool) (candidate : stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme)
         (T : choiceType) (k : bool -> raw_code T) (h : heap),
         get_heap h (stateful_rom.sf_st_loc fxmss_sf_scheme) = None
         -> Pr_code (x ← stateful_rom.forge_body fxmss_sf_scheme bit candidate ;;
                    k x) h = dnull).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_forge_repeated_no_setup :
  forall (q_s q_h : nat) (candidate : stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme)
         (answer : bool),
         AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
           (guard_calls
              (stateful_rom.FORGE, (stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme, 'bool))
              candidate 2 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_sign_budget_abort :
  forall (q_s : nat) (cm : stateful_rom.sf_Msg fxmss_sf_scheme) (h : heap) (st : stateful_rom.sf_Sk fxmss_sf_scheme × stateful_rom.sf_Pk fxmss_sf_scheme),
         get_heap h (stateful_rom.sf_st_loc fxmss_sf_scheme) = Some st
         -> get_heap h stateful_rom.sf_done_loc = false
           -> q_s <= get_heap h stateful_rom.sf_scnt_loc
             -> Pr_code (stateful_rom.sign_body fxmss_sf_scheme q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_hash_budget_abort :
  forall (q_h : nat) (x : stateful_rom.sf_Hin fxmss_sf_scheme) (h : heap) (st : stateful_rom.sf_Sk fxmss_sf_scheme × stateful_rom.sf_Pk fxmss_sf_scheme),
         get_heap h (stateful_rom.sf_st_loc fxmss_sf_scheme) = Some st
         -> get_heap h stateful_rom.sf_done_loc = false
           -> q_h <= get_heap h stateful_rom.sf_hcnt_loc
             -> Pr_code (stateful_rom.hash_body fxmss_sf_scheme q_h x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_forge_budget_abort :
  forall (bit : bool) (candidate : stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme)
         (h : heap) (st : stateful_rom.sf_Sk fxmss_sf_scheme × stateful_rom.sf_Pk fxmss_sf_scheme),
         get_heap h (stateful_rom.sf_st_loc fxmss_sf_scheme) = Some st
         -> get_heap h stateful_rom.sf_done_loc = true
           -> Pr_code (stateful_rom.forge_body fxmss_sf_scheme bit candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_gen_invalid :
  forall sp : stateful_rom.sf_Setup fxmss_sf_scheme,
         ~~ stateful_rom.sf_setup_valid fxmss_sf_scheme sp -> stateful_rom.gen_body fxmss_sf_scheme sp = fail).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_gen_twice_abort :
  forall (sp : stateful_rom.sf_Setup fxmss_sf_scheme) (h : heap) (st : stateful_rom.sf_Sk fxmss_sf_scheme × stateful_rom.sf_Pk fxmss_sf_scheme),
         get_heap h (stateful_rom.sf_st_loc fxmss_sf_scheme) = Some st
         -> Pr_code (stateful_rom.gen_body fxmss_sf_scheme sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_sign_no_key :
  forall (q_s : nat) (cm : stateful_rom.sf_Msg fxmss_sf_scheme) (h : heap),
         get_heap h (stateful_rom.sf_st_loc fxmss_sf_scheme) = None
         -> Pr_code (stateful_rom.sign_body fxmss_sf_scheme q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_hash_only :
  forall (q_s q_h : nat) (x : stateful_rom.sf_Hin fxmss_sf_scheme) (n : nat) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_eucma_game q_s q_h)
    (guard_calls (stateful_rom.HASH, (stateful_rom.sf_Hin fxmss_sf_scheme,
      'option (stateful_rom.sf_Hout fxmss_sf_scheme))) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_gen_after_forge :
  forall (sp : stateful_rom.sf_Setup fxmss_sf_scheme) (h : heap),
         get_heap h stateful_rom.sf_done_loc = true
         -> Pr_code (stateful_rom.gen_body fxmss_sf_scheme sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_sign_after_forge :
  forall (q_s : nat) (cm : stateful_rom.sf_Msg fxmss_sf_scheme) (h : heap),
         get_heap h stateful_rom.sf_done_loc = true
         -> Pr_code (stateful_rom.sign_body fxmss_sf_scheme q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_hash_after_forge :
  forall (q_h : nat) (x : stateful_rom.sf_Hin fxmss_sf_scheme) (h : heap),
         get_heap h stateful_rom.sf_done_loc = true
         -> Pr_code (stateful_rom.hash_body fxmss_sf_scheme q_h x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.experiment.fxmss_eucma_forge_after_forge :
  forall (b : bool) (candidate : stateful_rom.sf_Msg fxmss_sf_scheme × stateful_rom.sf_Sig fxmss_sf_scheme)
         (h : heap),
         get_heap h stateful_rom.sf_done_loc = true
         -> Pr_code (stateful_rom.forge_body fxmss_sf_scheme b candidate) h = Pr_code fail h).

End Concrete_experiment_pins.

(** PORT-12: batched leaf and committed-message guards. *)
From Shrincs.internal.ssprove.fxmss Require Import leaf.opening leaf.known_message_game guard.leaf.
Module Leaf_batch_pins.
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.leaf_opening_check_no_setup :
  forall (P : shrincs_fxmss_params) (q : leaf_opening_opening) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.opening.G_leaf_opening P)
    (guard_calls (leaf_opening_check, (leaf_opening_opening, 'bool)) q 1 answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.leaf_opening_gen_repeated :
  forall (P : shrincs_fxmss_params) (sp : shrincs_fxmss_structure) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.opening.G_leaf_opening P)
    (guard_calls (leaf_opening_gen, (shrincs_fxmss_structure, leaf_opening_public)) sp n answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.leaf_opening_sign_repeated :
  forall (P : shrincs_fxmss_params) (q : 'nat × bytes 32) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.opening.G_leaf_opening P)
    (guard_calls (leaf_opening_sign, ('nat × bytes 32, 'option leaf_opening_signature))
      q n answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.leaf_opening_eval_repeated :
  forall (P : shrincs_fxmss_params) (q : leaf_opening_eval_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.opening.G_leaf_opening P)
    (guard_calls (leaf_opening_eval, (leaf_opening_eval_input, bytes 16)) q n answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.leaf_opening_check_budget_abort :
  forall (P : shrincs_fxmss_params) (bit : bool) (q : leaf_opening_opening)
    (st : leaf_opening_state) (h : heap),
  get_heap h leaf_opening_st_loc = Some st ->
  size (shrincs_fxmss_schedule st.2) <= q.1 ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.opening.G_leaf_opening P bit)
    (leaf_opening_check, (leaf_opening_opening, 'bool)) q) h = Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.known_message_check_no_setup :
  forall (P : shrincs_fxmss_params) (q : leaf_opening_opening) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.known_message_game.G_known_message P)
    (guard_calls (known_message_check, (leaf_opening_opening, 'bool)) q 1 answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.known_message_check_budget_abort :
  forall (P : shrincs_fxmss_params) (bit : bool) (q : leaf_opening_opening)
    (st : leaf_opening_state) (h : heap),
  get_heap h leaf_opening_st_loc = Some st ->
  size (shrincs_fxmss_schedule st.2) <= q.1 ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.known_message_game.G_known_message P bit)
    (known_message_check, (leaf_opening_opening, 'bool)) q) h = Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.leaf.known_message_sign_consumes_failed :
  forall (j : nat) (st : leaf_opening_state) (h : heap),
  get_heap h leaf_opening_st_loc = Some st ->
  j < size (shrincs_fxmss_schedule st.2) ->
  j \notin get_heap h leaf_opening_slog_loc ->
  nth None (get_heap h known_message_cache_loc) j = None ->
  Pr_code (known_message_sign_body j) h = Pr_code (ret None)
    (set_heap h leaf_opening_slog_loc (j :: get_heap h leaf_opening_slog_loc))).
End Leaf_batch_pins.

(** PORT-12: seed-sharing batch scheduler guards. *)
From Shrincs.internal.ssprove.lib Require Import games.scheduled_batch guard.scheduled_batch.
From Shrincs.internal.ssprove.fxmss Require Import leaf.batch leaf.fixed_batch guard.batch.
Module Scheduled_batch_pins.
Check (Shrincs.internal.ssprove.lib.guard.scheduled_batch.scheduled_ud_gen_invalid_pin :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
    (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (answer : bool),
  target_class pin.1 ->
  AdvOf (Shrincs.internal.ssprove.lib.games.scheduled_batch.G_scheduled_ud T target_class p pin)
    (guard_calls (scheduled_gen,
      ('list ('option (th_T T)), batch_output T)) ts 1 answer) = 0%R).
Check (Shrincs.internal.ssprove.lib.guard.scheduled_batch.scheduled_ud_gen_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
    (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (b : bool) (h : heap),
  get_heap h scheduled_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.lib.games.scheduled_batch.G_scheduled_ud T target_class p pin b)
    (scheduled_gen, ('list ('option (th_T T)), batch_output T)) ts) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.lib.guard.scheduled_batch.scheduled_ud_eval_repeated :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
    (pin : th_T T × th_M T) (q : th_T T × th_M T) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.scheduled_batch.G_scheduled_ud T target_class p pin)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) q n answer) = 0%R).
Check (Shrincs.internal.ssprove.lib.guard.scheduled_batch.scheduled_pre_gen_invalid_pin :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
    (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (answer : bool),
  target_class pin.1 ->
  AdvOf (Shrincs.internal.ssprove.lib.games.scheduled_batch.G_scheduled_pre T target_class p pin)
    (guard_calls (scheduled_gen,
      ('list ('option (th_T T)), batch_output T)) ts 1 answer) = 0%R).
Check (Shrincs.internal.ssprove.lib.guard.scheduled_batch.scheduled_pre_gen_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
    (pin : th_T T × th_M T) (ts : seq (option (th_T T))) (b : bool) (h : heap),
  get_heap h scheduled_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.lib.games.scheduled_batch.G_scheduled_pre T target_class p pin b)
    (scheduled_gen, ('list ('option (th_T T)), batch_output T)) ts) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.lib.guard.scheduled_batch.scheduled_pre_eval_repeated :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
    (pin : th_T T × th_M T) (q : th_T T × th_M T) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.scheduled_batch.G_scheduled_pre T target_class p pin)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) q n answer) = 0%R).
Check (Shrincs.internal.ssprove.lib.guard.scheduled_batch.scheduled_pre_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool) (p : nat)
    (pin : th_T T × th_M T) (q : 'nat × th_M T) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.scheduled_batch.G_scheduled_pre T target_class p pin)
    (guard_calls (scheduled_check, ('nat × th_M T, 'bool)) q 1 answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.batch.leaf_batch_ud_sign_no_setup :
  forall (s : nat) (p : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.batch.G_leaf_batch_ud s p)
    (guard_calls (leaf_batch_sign, ('unit, 'option fixed_signature))
      tt 1 answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.batch.leaf_batch_pre_sign_no_setup :
  forall (p : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.batch.G_leaf_batch_pre p)
    (guard_calls (leaf_batch_sign, ('unit, 'option fixed_signature))
      tt 1 answer) = 0%R).
Check (Shrincs.internal.ssprove.fxmss.guard.batch.leaf_batch_pre_check_no_setup :
  forall (p : nat) (q : 'nat × th_M shrincs_thf) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.leaf.batch.G_leaf_batch_pre p)
    (guard_calls (leaf_batch_check, ('nat × th_M shrincs_thf, 'bool))
      q 1 answer) = 0%R).
End Scheduled_batch_pins.

(* Full-signature and tree-classifier protocol guards. *)
From Shrincs.internal.ssprove.fxmss Require Import tree.forgery guard.forgery.

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.forgery.forge_full_signature_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (keep : shrincs_fxmss_full_keep)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.forgery.G_forge_full_signature P Q keep bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

From Shrincs.internal.ssprove.fxmss Require Import tree.classify guard.tree.

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_gen_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_gen_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_sign_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_hash_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_hash_over_budget :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_forge_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_gen_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_sign_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_sign_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_sign_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_hash_only :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_hash_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_hash_budget_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_forge_after_forge :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.fxmss.guard.tree.gtree_gen_twice_abort :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
    (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.tree.classify.G_tree_free P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).


Module Leaf_context_pins.
From Shrincs.internal.ssprove.fxmss Require Import
  repro.games digest.games guard.repro guard.digest.

(* ------------------------------------------------------------------ *)
(** ** Reprogramming context *)

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_gen_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_gen_over_budget :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_sign_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_sign_over_budget :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_hash_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_hash_over_budget :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_forge_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_gen_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_sign_no_key :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_sign_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_sign_budget_abort :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_hash_only :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_hash_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_hash_budget_abort :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_forge_no_key :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_forge_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.repro.g_forge_reprogrammed_gen_twice_abort :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.repro.games.G_forge_reprogrammed P Q bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

(* ------------------------------------------------------------------ *)
(** ** Digest context *)

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_gen_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_gen_over_budget :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (sp : shrincs_fxmss_setup) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_sign_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_sign_over_budget :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm (shrincs_fxmss_sign_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_hash_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_hash_over_budget :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (x : shrincs_fxmss_hmsg_input) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x (shrincs_fxmss_hash_budget Q).+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_forge_no_setup :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls shrincs_fxmss_forge_op candidate 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_gen_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (sp : shrincs_fxmss_setup) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_sign_no_key :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_sign_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (cm : shrincs_fxmss_message) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_sign_budget_abort :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (cm : shrincs_fxmss_message) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_sign_budget Q <= get_heap h shrincs_fxmss_scnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_hash_only :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (x : shrincs_fxmss_hmsg_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter)
    (guard_calls (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_hash_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_hash_budget_abort :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (x : shrincs_fxmss_hmsg_input) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  get_heap h shrincs_fxmss_done_loc = false ->
  (shrincs_fxmss_hash_budget Q <= get_heap h shrincs_fxmss_hcnt_loc)%N ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_hash, (shrincs_fxmss_hmsg_input, 'option (bytes 32))) x) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_forge_no_key :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_forge_after_forge :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_forge, (shrincs_fxmss_message × shrincs_fxmss_bytes, 'bool)) candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.digest_gen_twice_abort :
  forall (P : params.shrincs_fxmss_params) (Q : params.shrincs_fxmss_resources) (filter : bool) (bit : bool) (sp : shrincs_fxmss_setup) (h : heap)
    (st : shrincs_fxmss_state),
  get_heap h shrincs_fxmss_st_loc = Some st ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest P Q filter bit)
    (shrincs_fxmss_op_gen, (shrincs_fxmss_setup, bytes 48)) sp) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.g_digest_preassigned_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (bit : bool)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest_preassigned P Q bit) shrincs_fxmss_forge_op candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.g_digest_filtered_forge_no_key :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (bit : bool)
    (candidate : shrincs_fxmss_message × shrincs_fxmss_bytes) (h : heap),
  get_heap h shrincs_fxmss_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.digest.games.G_digest_filtered P Q bit) shrincs_fxmss_forge_op candidate) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.g_digest_preassigned_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest_preassigned P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.digest.g_digest_filtered_sign_no_setup :
  forall (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources) (cm : shrincs_fxmss_message) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.fxmss.digest.games.G_digest_filtered P Q)
    (guard_calls (shrincs_fxmss_op_sign, (shrincs_fxmss_message, 'option shrincs_fxmss_bytes)) cm 1 answer) = 0%R).

End Leaf_context_pins.


Module Leaf_ud_prepared_pins.
From Shrincs.internal.ssprove.fxmss Require Import shape leaf.uniform.
From Shrincs.internal.ssprove.fxmss.guard Require Import uniform.
Check (Shrincs.internal.ssprove.fxmss.guard.uniform.leaf_roots_sign_no_setup :
  forall (r : nat) (h : heap),
  get_heap h leaf_batch_cache_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.uniform.G_leaf_roots r)
    (leaf_batch_sign, ('unit, 'option fixed_signature)) tt) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.uniform.leaf_roots_gen_phase_abort :
  forall (r : nat) (q : shrincs_fxmss_structure × shrincs_fxmss_digest_table) (h : heap),
  get_heap h leaf_prepared_done_loc = true ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.uniform.G_leaf_roots r)
    (leaf_prepared_gen, (shrincs_fxmss_structure × shrincs_fxmss_digest_table, fixed_public)) q) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.uniform.leaf_roots_gen_illegal :
  forall (r : nat) (q : shrincs_fxmss_structure × shrincs_fxmss_digest_table) (h : heap),
  ~~ shrincs_fxmss_structure_legal q.1.1 q.1.2 ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.uniform.G_leaf_roots r)
    (leaf_prepared_gen, (shrincs_fxmss_structure × shrincs_fxmss_digest_table, fixed_public)) q) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.uniform.leaf_roots_eval_in_class :
  forall (r : nat) (q : th_T shrincs_thf × th_M shrincs_thf) (h : heap),
  wots_c_hash_class q.1 ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.uniform.G_leaf_roots r)
    (EVAL, (th_T shrincs_thf × th_M shrincs_thf, bytes 16)) q) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.uniform.leaf_roots_sign_no_setup_adv :
  forall (r0 r1 : nat) (answer : bool),
  AdvOf (fun b => Shrincs.internal.ssprove.fxmss.leaf.uniform.G_leaf_roots
    (if b then r0 else r1))
    (guard_calls (leaf_batch_sign, ('unit, 'option fixed_signature))
      tt 1 answer) = 0%R).
End Leaf_ud_prepared_pins.
From Shrincs.internal.ssprove.fxmss Require Import guard.prf_msg.

Check (Shrincs.internal.ssprove.fxmss.guard.prf_msg.shrincs_prf_msg_query_repeated_abort :
  forall (q : nat) (m : kh_M shrincs_khf_prf_msg) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_prf_msg_game q)
    (guard_calls (prf.FQUERY,
      (kh_M shrincs_khf_prf_msg, kh_N shrincs_khf_prf_msg)) m q.+1 answer) = 0%R).

Check (Shrincs.internal.ssprove.fxmss.guard.prf_msg.shrincs_prf_msg_query_budget_abort :
  forall (q : nat) (b : bool) (m : kh_M shrincs_khf_prf_msg) (h : heap),
  (q <= size (get_heap h (prf.prf_qs_loc shrincs_khf_prf_msg)))%N ->
  Pr_code (resolve (Shrincs.schemes.shrincs_prf_msg_game q b)
    (prf.FQUERY, (kh_M shrincs_khf_prf_msg, kh_N shrincs_khf_prf_msg)) m) h =
    Pr_code fail h).

Module Leaf_primitive_pins.
From Shrincs.internal.ssprove.fxmss Require Import leaf.prepared leaf.commitments.
From Shrincs.internal.ssprove.fxmss.guard Require Import prepared.
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_gen_phase_abort :
  forall (r : nat) (sp : shrincs_fxmss_structure) (sd : shrincs_fxmss_digest_table) (h : heap),
  isSome (get_heap h prepared_leaf_st_loc) ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_gen, (shrincs_fxmss_structure × shrincs_fxmss_digest_table, leaf_opening_public)) (sp, sd)) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_gen_illegal :
  forall (r : nat) (sp : shrincs_fxmss_structure) (sd : shrincs_fxmss_digest_table) (h : heap),
  ~~ shrincs_fxmss_structure_legal sp.1 sp.2 ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_gen, (shrincs_fxmss_structure × shrincs_fxmss_digest_table, leaf_opening_public)) (sp, sd)) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_gen_missing_digest :
  forall (r : nat) (sp : shrincs_fxmss_structure) (sd : shrincs_fxmss_digest_table) (h : heap),
  ~~ leaf_digest_total (shrincs_fxmss_schedule sp) sd ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_gen, (shrincs_fxmss_structure × shrincs_fxmss_digest_table, leaf_opening_public)) (sp, sd)) h =
    Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_sign_no_setup :
  forall (r : nat) (j : nat) (h : heap),
  get_heap h prepared_leaf_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_sign, ('nat, 'option leaf_opening_signature)) j) h = Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_check_no_setup :
  forall (r : nat) (q : leaf_opening_opening) (h : heap),
  get_heap h prepared_leaf_st_loc = None ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_check, (leaf_opening_opening, 'bool)) q) h = Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_sign_consumed :
  forall (r : nat) (j : nat) (h : heap),
  j \in get_heap h prepared_leaf_slog_loc ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_sign, ('nat, 'option leaf_opening_signature)) j) h = Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_sign_outside_schedule :
  forall (r : nat) (j : nat) (h : heap) (st : leaf_opening_state),
  get_heap h prepared_leaf_st_loc = Some st ->
  ~~ (j < size (shrincs_fxmss_schedule st.2)) ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_sign, ('nat, 'option leaf_opening_signature)) j) h = Pr_code fail h).
Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_check_outside_schedule :
  forall (r : nat) (q : leaf_opening_opening) (h : heap) (st : leaf_opening_state),
  get_heap h prepared_leaf_st_loc = Some st ->
  ~~ (q.1 < size (shrincs_fxmss_schedule st.2)) ->
  Pr_code (resolve (Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf r)
    (known_message_check, (leaf_opening_opening, 'bool)) q) h = Pr_code fail h).
End Leaf_primitive_pins.

Check (Shrincs.internal.ssprove.fxmss.guard.prepared.prepared_leaf_sign_no_setup_adv :
  forall (r0 r1 : nat) (answer : bool),
  AdvOf (fun b => Shrincs.internal.ssprove.fxmss.leaf.prepared.G_prepared_leaf
    (if b then r0 else r1))
    (guard_calls (known_message_sign, ('nat, 'option leaf_opening_signature)) 0 1 answer) = 0%R).

(* Full SHRINCS path-selection protocol guards. *)
From Shrincs.internal.ssprove.lib Require Import guard.path_rom.
From Shrincs.internal.ssprove.shrincs Require Import guard.path_rom.

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_gen_no_setup :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (sp : path_rom.ps_Setup S0) (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.GEN, (path_rom.ps_Setup S0, path_rom.ps_Pk S0)) sp 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_gen_over_budget :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (sp : path_rom.ps_Setup S0) (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.GEN, (path_rom.ps_Setup S0, path_rom.ps_Pk S0)) sp 2 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_no_setup :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (cm : path_rom.ps_Msg S0 × 'bool) (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.SIGN, (path_rom.ps_Msg S0 × 'bool, 'option (path_rom.ps_Sig S0))) cm 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_repeated_no_setup :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (cm : path_rom.ps_Msg S0 × 'bool) (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.SIGN, (path_rom.ps_Msg S0 × 'bool, 'option (path_rom.ps_Sig S0))) cm q_s.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_hash_no_setup :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (x : path_rom.ps_Hin S0) (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.HASH, (path_rom.ps_Hin S0, 'option (path_rom.ps_Hout S0))) x 1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_hash_over_budget :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (x : path_rom.ps_Hin S0) (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.HASH, (path_rom.ps_Hin S0, 'option (path_rom.ps_Hout S0))) x q_h.+1 answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_forge_no_setup :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (candidate :
                                                           path_rom.ps_Msg S0 ×
                                                           path_rom.ps_Sig S0)
         (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.FORGE, (path_rom.ps_Msg S0 × path_rom.ps_Sig S0, 'bool)) candidate 1
              answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_terminal_no_key :
  forall (S : path_rom.path_rom_scheme) (bit : bool) (candidate : path_rom.ps_Msg S × path_rom.ps_Sig S)
         (T : choiceType) (k : bool -> raw_code T) (h : heap),
         get_heap h (path_rom.ps_st_loc S) = None
         -> Pr_code (x ← path_rom.forge_body S bit candidate ;;
                    k x) h = dnull).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_forge_repeated_no_setup :
  forall (S0 : path_rom.path_rom_scheme) (q_s q_h : nat) (candidate :
                                                           path_rom.ps_Msg S0 ×
                                                           path_rom.ps_Sig S0)
         (answer : bool),
         AdvOf (Shrincs.games.path_rom.EUCMA_game S0 q_s q_h)
           (guard_calls (path_rom.FORGE, (path_rom.ps_Msg S0 × path_rom.ps_Sig S0, 'bool)) candidate 2
              answer) =
         0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_budget_abort :
  forall (S : path_rom.path_rom_scheme) (q_s : nat) (cm : path_rom.ps_Msg S × 'bool)
         (h : heap) (st : path_rom.ps_Sk S × path_rom.ps_Pk S),
         get_heap h (path_rom.ps_st_loc S) = Some st
         -> get_heap h path_rom.ps_done_loc = false
           -> q_s <= get_heap h path_rom.ps_scnt_loc
             -> Pr_code (path_rom.sign_body S q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_hash_budget_abort :
  forall (S : path_rom.path_rom_scheme) (q_h : nat) (x : path_rom.ps_Hin S)
         (h : heap) (st : path_rom.ps_Sk S × path_rom.ps_Pk S),
         get_heap h (path_rom.ps_st_loc S) = Some st
         -> get_heap h path_rom.ps_done_loc = false
           -> q_h <= get_heap h path_rom.ps_hcnt_loc
             -> Pr_code (path_rom.hash_body S q_h x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_forge_budget_abort :
  forall (S : path_rom.path_rom_scheme) (bit : bool) (candidate : path_rom.ps_Msg S × path_rom.ps_Sig S)
         (h : heap) (st : path_rom.ps_Sk S × path_rom.ps_Pk S),
         get_heap h (path_rom.ps_st_loc S) = Some st
         -> get_heap h path_rom.ps_done_loc = true
           -> Pr_code (path_rom.forge_body S bit candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_gen_invalid :
  forall (S : path_rom.path_rom_scheme) (sp : path_rom.ps_Setup S),
         ~~ path_rom.ps_setup_valid S sp -> path_rom.gen_body S sp = fail).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_gen_twice_abort :
  forall (S : path_rom.path_rom_scheme) (sp : path_rom.ps_Setup S) (h : heap)
         (st : path_rom.ps_Sk S × path_rom.ps_Pk S),
         get_heap h (path_rom.ps_st_loc S) = Some st
         -> Pr_code (path_rom.gen_body S sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_no_key :
  forall (S : path_rom.path_rom_scheme) (q_s : nat) (cm : path_rom.ps_Msg S × 'bool) (h : heap),
         get_heap h (path_rom.ps_st_loc S) = None
         -> Pr_code (path_rom.sign_body S q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_hash_only :
  forall (S : path_rom.path_rom_scheme) (q_s q_h : nat)
    (x : path_rom.ps_Hin S) (n : nat) (answer : bool),
  AdvOf (Shrincs.games.path_rom.EUCMA_game S q_s q_h)
    (guard_calls (path_rom.HASH, (path_rom.ps_Hin S, 'option (path_rom.ps_Hout S))) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_gen_after_forge :
  forall (S : path_rom.path_rom_scheme) (sp : path_rom.ps_Setup S) (h : heap),
         get_heap h path_rom.ps_done_loc = true -> Pr_code (path_rom.gen_body S sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_after_forge :
  forall (S : path_rom.path_rom_scheme) (q_s : nat) (cm : path_rom.ps_Msg S × 'bool) (h : heap),
         get_heap h path_rom.ps_done_loc = true
         -> Pr_code (path_rom.sign_body S q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_hash_after_forge :
  forall (S : path_rom.path_rom_scheme) (q_h : nat) (x : path_rom.ps_Hin S) (h : heap),
         get_heap h path_rom.ps_done_loc = true -> Pr_code (path_rom.hash_body S q_h x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_forge_after_forge :
  forall (S : path_rom.path_rom_scheme) (b : bool) (candidate : path_rom.ps_Msg S × path_rom.ps_Sig S)
         (h : heap),
         get_heap h path_rom.ps_done_loc = true
         -> Pr_code (path_rom.forge_body S b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_forge_false :
  forall (S : path_rom.path_rom_scheme) (candidate : path_rom.ps_Msg S × path_rom.ps_Sig S)
    (h : heap),
  dfst (Pr_code (path_rom.forge_body S false candidate) h) true = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_forger_run :
  forall (S : path_rom.path_rom_scheme) (LA : Locations)
    (c : raw_code (path_rom.ps_Msg S × path_rom.ps_Sig S))
    (vc : ValidCode LA (path_rom.I_EUCMA_prefix S) c),
  resolve (val (path_rom.canonical_forger S LA c vc)) RUN tt = path_rom.measure S c).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_resolve_forge :
  forall (S : path_rom.path_rom_scheme) (q_s q_h : nat) (b : bool)
    (candidate : path_rom.ps_Msg S × path_rom.ps_Sig S),
  resolve (val (path_rom.EUCMA_game S q_s q_h b))
    (mkopsig path_rom.FORGE (path_rom.ps_Msg S × path_rom.ps_Sig S) 'bool) candidate =
  path_rom.forge_body S b candidate).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_measure_false :
  forall (S : path_rom.path_rom_scheme) (q_s q_h : nat)
    (c : raw_code (path_rom.ps_Msg S × path_rom.ps_Sig S)) (h : heap),
  dfst (Pr_code (code_link (path_rom.measure S c)
    (val (path_rom.EUCMA_game S q_s q_h false))) h) true = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_measure_rename :
  forall (S : path_rom.path_rom_scheme) (pi : fperm.FPerm.fperm_of (Phant atom))
    (c : raw_code (path_rom.ps_Msg S × path_rom.ps_Sig S)),
  pi ∙ path_rom.measure S c = path_rom.measure S (pi ∙ c)).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_ideal_zero :
  forall (S : path_rom.path_rom_scheme) (q_s q_h : nat) (LA : Locations)
    (c : raw_code (path_rom.ps_Msg S × path_rom.ps_Sig S))
    (vc : ValidCode LA (path_rom.I_EUCMA_prefix S) c),
  Pr' (path_rom.canonical_forger S LA c vc ∘
    path_rom.EUCMA_game S q_s q_h false)%sep true = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_advantage_success :
  forall (S : path_rom.path_rom_scheme) (q_s q_h : nat) (LA : Locations)
    (c : raw_code (path_rom.ps_Msg S × path_rom.ps_Sig S))
    (vc : ValidCode LA (path_rom.I_EUCMA_prefix S) c),
  AdvOf (path_rom.EUCMA_game S q_s q_h) (path_rom.canonical_forger S LA c vc) =
  Pr' (path_rom.canonical_forger S LA c vc ∘
    path_rom.EUCMA_game S q_s q_h true)%sep true).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_forge_ignore :
  forall (S : path_rom.path_rom_scheme) (candidate : path_rom.ps_Msg S × path_rom.ps_Sig S)
    (T : choice_type) (c : raw_code T),
  bind (path_rom.forge_body S true candidate) (fun _ => c) =
  bind (path_rom.forge_body S false candidate) (fun _ => c)).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_domain_refusal :
  forall (S : path_rom.path_rom_scheme) (q_s : nat) (q : path_rom.ps_Msg S × 'bool)
    (h : heap) (st : path_rom.ps_Sk S × path_rom.ps_Pk S),
  get_heap h (path_rom.ps_st_loc S) = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (get_heap h path_rom.ps_scnt_loc < q_s)%N ->
  ~~ path_rom.ps_message_valid S q.1 ->
  Pr_code (path_rom.sign_body S q_s q) h =
    Pr_code (ret None)
      (set_heap (set_heap h path_rom.ps_scnt_loc (get_heap h path_rom.ps_scnt_loc).+1)
        (path_rom.ps_log_loc S) (q.1 :: get_heap h (path_rom.ps_log_loc S)))).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_transition :
  forall (S : path_rom.path_rom_scheme) (q_s : nat) (q : path_rom.ps_Msg S × 'bool)
    (h : heap) (st : path_rom.ps_Sk S × path_rom.ps_Pk S),
  get_heap h (path_rom.ps_st_loc S) = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (get_heap h path_rom.ps_scnt_loc < q_s)%N ->
  path_rom.ps_message_valid S q.1 ->
  Pr_code (path_rom.sign_body S q_s q) h =
  Pr_code
    ('(sk', (query, aux)) ← path_rom.ps_sign_prepare S st.1 q.1 q.2 ;;
     #put path_rom.ps_st_loc S := Some (sk', st.2) ;;
     md ← path_rom.optional_lookup S query ;;
     ret (path_rom.ps_sign_finish S aux md))
    (set_heap (set_heap h path_rom.ps_scnt_loc (get_heap h path_rom.ps_scnt_loc).+1)
      (path_rom.ps_log_loc S) (q.1 :: get_heap h (path_rom.ps_log_loc S)))).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_check_replay :
  forall (S : path_rom.path_rom_scheme) (cm : path_rom.ps_Msg S)
    (sig : path_rom.ps_Sig S) (h : heap),
  cm \in get_heap h (path_rom.ps_log_loc S) ->
  dfst (Pr_code (path_rom.check_body S (cm,sig)) h) true = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_return_logged :
  forall (T : choice_type) (v w : T) (S : path_rom.path_rom_scheme)
    (cm : path_rom.ps_Msg S) (h h' : heap),
  cm \in get_heap h (path_rom.ps_log_loc S) ->
  cm \notin get_heap h' (path_rom.ps_log_loc S) ->
  Pr_code (ret v) h (w,h') = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_sign_log :
  forall (S : path_rom.path_rom_scheme) (q_s : nat) (q : path_rom.ps_Msg S × 'bool)
    (h : heap) (response : 'option (path_rom.ps_Sig S)) (h' : heap),
  q.1 \notin get_heap h' (path_rom.ps_log_loc S) ->
  Pr_code (path_rom.sign_body S q_s q) h (response,h') = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.path_rom.ps_attempt_replay :
  forall (S : path_rom.path_rom_scheme) (q_s : nat) (cm : path_rom.ps_Msg S)
    (stateless : bool) (h : heap) (response : 'option (path_rom.ps_Sig S))
    (h' : heap) (sig : path_rom.ps_Sig S),
  Pr_code (path_rom.sign_body S q_s (cm,stateless)) h (response,h') != 0%R ->
  dfst (Pr_code (path_rom.forge_body S true (cm,sig)) h') true = 0%R).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_forge_no_setup :
  forall (hedged : bool) (q_s q_h : nat)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_eucma_game hedged q_s q_h)
    (guard_calls (path_rom.FORGE, (shrincs_message × shrincs_signature, 'bool))
      candidate 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_advantage_success :
  forall (hedged : bool) (q_s q_h : nat) (LA : Locations)
    (c : raw_code (shrincs_message × shrincs_signature))
    (vc : ValidCode LA (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c),
  AdvOf (Shrincs.schemes.shrincs_eucma_game hedged q_s q_h) (shrincs_forger hedged LA c vc) =
  Pr' (shrincs_forger hedged LA c vc ∘ shrincs_eucma_game hedged q_s q_h true)%sep true).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateful_prepare :
  forall (hedged : bool) (sk : shrincs_secret) (cm : shrincs_message),
  (shrincs_sign_prepare hedged sk cm false :
    raw_code (shrincs_secret × ('option fxmss_sf_hash_input × shrincs_sign_aux))) =
  ret (fxmss_sf_sign_next sk cm,
    (fxmss_sf_sign_query sk cm, (sk, (cm, (false, None)))))).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateless_prepare :
  forall (hedged : bool) (sk : shrincs_secret) (cm : shrincs_message),
  (shrincs_sign_prepare hedged sk cm true :
    raw_code (shrincs_secret × ('option fxmss_sf_hash_input × shrincs_sign_aux))) =
  (opt_rand ← (if hedged then r ← dBytes 16 ;; ret (Some r) else ret None) ;;
   ret (sk, (None, (sk, (cm, (true, opt_rand))))))).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateful_exhausted :
  forall (hedged : bool) (sk : shrincs_secret) (cm : shrincs_message),
  spec.shrincs_sf_leaf_select (spec.slice sk.1 64 2) sk.2 = None ->
  (shrincs_sign_prepare hedged sk cm false :
    raw_code (shrincs_secret × ('option fxmss_sf_hash_input × shrincs_sign_aux))) =
  ret ((sk.1, None), (None, (sk, (cm, (false, None)))))).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateful_refusal :
  forall (sk : shrincs_secret) (cm : shrincs_message) (opt_rand : option (bytes 16)),
  shrincs_sign_finish (sk, (cm, (false, opt_rand))) None = None).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateful_finish :
  forall (sk : shrincs_secret) (cm : shrincs_message) (opt_rand : option (bytes 16))
    (md : bytes 32),
  shrincs_sign_finish (sk, (cm, (false, opt_rand))) (Some md) =
  shrincs_sf_sign_with_digest cm.2 cm.1 sk.1 sk.2 md).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateless_finish :
  forall (sk : shrincs_secret) (cm : shrincs_message) (opt_rand : option (bytes 16))
    (md : option (bytes 32)),
  shrincs_sign_finish (sk, (cm, (true, opt_rand))) md =
  spec.shrincs_sign cm.2 cm.1 sk.1 None opt_rand).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateless_verify_query :
  forall (pk : bytes 48) (cm : shrincs_message) (rest : shrincs_signature),
  fxmss_sf_verify_query pk cm (spec.uint jasmin_wsize.U8 spec.FXMSS_HEIGHT :: rest) = None).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateless_verify_finish :
  forall (pk : bytes 48) (cm : shrincs_message) (rest : shrincs_signature),
  shrincs_verify_finish pk cm (spec.uint jasmin_wsize.U8 spec.FXMSS_HEIGHT :: rest) None =
  spec.shrincs_verify cm.2 (spec.uint jasmin_wsize.U8 spec.FXMSS_HEIGHT :: rest) cm.1 pk).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_stateful_parse_refusal :
  forall (pk : bytes 48) (cm : shrincs_message) (indicator : 'word jasmin_wsize.U8)
    (rest : shrincs_signature),
  indicator != spec.uint jasmin_wsize.U8 spec.FXMSS_HEIGHT ->
  fxmss_sf_verify_query pk cm (indicator :: rest) = None ->
  shrincs_verify_finish pk cm (indicator :: rest) None = false).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_empty_signature :
  forall (pk : bytes 48) (cm : shrincs_message) (md : option (bytes 32)),
  shrincs_verify_finish pk cm [::] md = false).

Check (@Shrincs.internal.ssprove.shrincs.guard.path_rom.shrincs_sign_stateful_transition :
  forall (hedged : bool) (q_s : nat) (cm : shrincs_message)
    (h : heap) (st : shrincs_secret × bytes 48),
  get_heap h (path_rom.ps_st_loc (shrincs_rom_scheme hedged)) = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (get_heap h path_rom.ps_scnt_loc < q_s)%N ->
  fxmss_sf_message_valid cm ->
  Pr_code (path_rom.sign_body (shrincs_rom_scheme hedged) q_s (cm,false)) h =
  Pr_code
    (md ← path_rom.optional_lookup (shrincs_rom_scheme hedged)
      (fxmss_sf_sign_query st.1 cm) ;;
     ret (shrincs_sign_finish (st.1, (cm, (false, None))) md))
    (set_heap
      (set_heap (set_heap h path_rom.ps_scnt_loc (get_heap h path_rom.ps_scnt_loc).+1)
        (path_rom.ps_log_loc (shrincs_rom_scheme hedged))
        (cm :: get_heap h (path_rom.ps_log_loc (shrincs_rom_scheme hedged))))
      (path_rom.ps_st_loc (shrincs_rom_scheme hedged))
      (Some (fxmss_sf_sign_next st.1 cm, st.2)))).

From Shrincs.internal.ssprove.slh Require Import games bridge.table guard.experiment.

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_gen_only :
  forall (hedged : bool) (q_s n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.slh.games.slh_ideal_eucma_game hedged q_s)
    (guard_calls (slh_GEN, ('unit, slh_public_key)) tt n answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_sign_only :
  forall (hedged : bool) (q_s : nat) (cm : slh_message) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.slh.games.slh_ideal_eucma_game hedged q_s)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm n answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_check_no_setup :
  forall (hedged : bool) (q_s : nat) (candidate : slh_message × slh_signature)
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.slh.games.slh_ideal_eucma_game hedged q_s)
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_check_abort_equiv :
  forall (T : choiceType) (b : bool) (candidate : slh_message × slh_signature)
    (k : raw_code T),
  bind (slh_forge_body b candidate) (fun _ => k) =
  bind (slh_check_body candidate) (fun _ => k)).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_sign_no_key :
  forall (hedged : bool) (q_s : nat) (cm : slh_message) (h : heap),
  get_heap h slh_state_loc = None ->
  Pr_code (slh_sign_body hedged q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_check_no_key :
  forall (b : bool) (candidate : slh_message × slh_signature) (h : heap),
  get_heap h slh_state_loc = None ->
  Pr_code (slh_forge_body b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_gen_twice :
  forall (h : heap) (st : shrincs_slh_secret_table × slh_public_key),
  get_heap h slh_state_loc = Some st ->
  Pr_code slh_gen_body h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_sign_budget_abort :
  forall (hedged : bool) (q_s : nat) (cm : slh_message) (h : heap)
    (st : shrincs_slh_secret_table × slh_public_key),
  get_heap h slh_state_loc = Some st ->
  get_heap h slh_done_loc = false ->
  (q_s <= get_heap h slh_count_loc)%N ->
  Pr_code (slh_sign_body hedged q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_gen_after_check :
  forall h : heap,
  get_heap h slh_done_loc = true ->
  Pr_code slh_gen_body h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_sign_after_check :
  forall (hedged : bool) (q_s : nat) (cm : slh_message) (h : heap),
  get_heap h slh_done_loc = true ->
  Pr_code (slh_sign_body hedged q_s cm) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_check_after_check :
  forall (b : bool) (candidate : slh_message × slh_signature) (h : heap),
  get_heap h slh_done_loc = true ->
  Pr_code (slh_forge_body b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.experiment.slh_sign_invalid :
  forall (hedged : bool) (q_s : nat) (cm : slh_message) (h : heap)
    (st : shrincs_slh_secret_table × slh_public_key),
  get_heap h slh_state_loc = Some st ->
  get_heap h slh_done_loc = false ->
  (get_heap h slh_count_loc < q_s)%N ->
  ~~ slh_message_valid cm ->
  Pr_code (slh_sign_body hedged q_s cm) h =
  Pr_code (ret None)
    (set_heap (set_heap h slh_count_loc (get_heap h slh_count_loc).+1)
      slh_log_loc (cm :: get_heap h slh_log_loc))).

From Shrincs.internal.ssprove.shrincs Require Import prf.experiment guard.prf.

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_post_prf_gen_only :
  forall (hedged : bool) (q_s q_h : nat) (sp : shrincs_setup) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.prf.experiment.shrincs_post_prf_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp n answer) = 0%R).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_post_prf_sign_only :
  forall (hedged : bool) (q_s q_h : nat) (q : shrincs_message × 'bool)
    (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.prf.experiment.shrincs_post_prf_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.SIGN (shrincs_message × 'bool)
      ('option shrincs_signature)) q n answer) = 0%R).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_post_prf_hash_only :
  forall (hedged : bool) (q_s q_h : nat) (x : fxmss_sf_hash_input)
    (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.prf.experiment.shrincs_post_prf_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.HASH fxmss_sf_hash_input
      ('option (bytes 32))) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_post_prf_terminal_abort_equiv :
  forall (hedged : bool) (q_s q_h : nat)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  (_ ← resolve (Shrincs.internal.ssprove.shrincs.prf.experiment.shrincs_post_prf_game hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (Shrincs.internal.ssprove.shrincs.prf.experiment.shrincs_post_prf_game hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer)).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_prf_sign_no_key :
  forall (randomizer : bytes 16 -> kh_M shrincs_khf_prf_msg -> raw_code (bytes 16))
    (hedged : bool) (q_s : nat) (q : shrincs_message × 'bool) (h : heap),
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_prf_sign_budget :
  forall (randomizer : bytes 16 -> kh_M shrincs_khf_prf_msg -> raw_code (bytes 16))
    (hedged : bool) (q_s : nat) (q : shrincs_message × 'bool) (h : heap)
    (st : shrincs_prf_state),
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (q_s <= get_heap h path_rom.ps_scnt_loc)%N ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_prf_sign_after_forge :
  forall (randomizer : bytes 16 -> kh_M shrincs_khf_prf_msg -> raw_code (bytes 16))
    (hedged : bool) (q_s : nat) (q : shrincs_message × 'bool) (h : heap)
    (st : shrincs_prf_state),
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_prf_gen_twice :
  forall (keys : bytes 16 -> shrincs_setup -> raw_code shrincs_prf_key_table)
    (msgkey : raw_code (bytes 16)) (sp : shrincs_setup) (h : heap)
    (st : shrincs_prf_state),
  get_heap h shrincs_prf_st_loc = Some st ->
  Pr_code (shrincs_prf_gen_body keys msgkey sp) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_prf_forge_no_key :
  forall (bit : bool) (candidate : shrincs_message × shrincs_signature) (h : heap),
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (shrincs_prf_forge_body bit candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_prf_forge_after_forge :
  forall (bit : bool) (candidate : shrincs_message × shrincs_signature)
    (h : heap) (st : shrincs_prf_state),
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (shrincs_prf_forge_body bit candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_prf_sign_invalid :
  forall (randomizer : bytes 16 -> kh_M shrincs_khf_prf_msg -> raw_code (bytes 16))
    (hedged : bool) (q_s : nat) (q : shrincs_message × 'bool) (h : heap)
    (st : shrincs_prf_state),
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (get_heap h path_rom.ps_scnt_loc < q_s)%N ->
  ~~ fxmss_sf_message_valid q.1 ->
  Pr_code (shrincs_prf_sign_body randomizer hedged q_s q) h =
  Pr_code (ret None)
    (set_heap (set_heap h path_rom.ps_scnt_loc (get_heap h path_rom.ps_scnt_loc).+1)
      shrincs_prf_log_loc (q.1 :: get_heap h shrincs_prf_log_loc))).

From Shrincs.internal.ssprove.shrincs Require Import prf.reduction.

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_keyed_terminal_abort_equiv :
  forall (hedged : bool) (q_s q_h : nat)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  (_ ← resolve (shrincs_keyed_game hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_keyed_game hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer)).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_sampledkey_terminal_abort_equiv :
  forall (hedged : bool) (q_s q_h : nat)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  (_ ← resolve (shrincs_sampledkey_game hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_sampledkey_game hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer)).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_R_prf_terminal_abort_equiv :
  forall (hedged : bool) (q_s q_h : nat)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  (_ ← resolve (shrincs_R_prf_memo hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_R_prf_memo hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer)).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_R_prf_msg_terminal_abort_equiv :
  forall (hedged : bool) (q_s q_h : nat)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  (_ ← resolve (shrincs_R_prf_msg_memo hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_R_prf_msg_memo hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer)).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_keyed_gen_only :
  forall (hedged : bool) (q_s q_h : nat) (sp : shrincs_setup) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.prf.reduction.shrincs_keyed_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp n answer) = 0%R).

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_sampledkey_gen_only :
  forall (hedged : bool) (q_s q_h : nat) (sp : shrincs_setup) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.prf.reduction.shrincs_sampledkey_game hedged q_s q_h)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp n answer) = 0%R).

From Shrincs.internal.ssprove.shrincs Require Import prf.message_async.

Check (@Shrincs.internal.ssprove.shrincs.guard.prf.shrincs_R_prf_msg_async_terminal_abort_equiv :
  forall (hedged : bool) (q_s q_h : nat)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  (_ ← resolve (shrincs_R_prf_msg_async hedged q_s q_h true)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer) =
  (_ ← resolve (shrincs_R_prf_msg_async hedged q_s q_h false)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate ;;
    ret answer)).

From Shrincs.internal.ssprove.shrincs Require Import router.split guard.split.

Check (Shrincs.internal.ssprove.shrincs.guard.split.shrincs_route_gen_guard :
  forall (hedged : bool) (q_s q_h : nat) (route : bool) (sp : shrincs_setup)
    (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.router.split.shrincs_post_prf_route_game
    hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.shrincs.guard.split.shrincs_route_sign_guard :
  forall (hedged : bool) (q_s q_h : nat) (route : bool)
    (request : shrincs_message × 'bool) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.router.split.shrincs_post_prf_route_game
    hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.SIGN (shrincs_message × 'bool)
      ('option shrincs_signature)) request n answer) = 0%R).

Check (Shrincs.internal.ssprove.shrincs.guard.split.shrincs_route_hash_guard :
  forall (hedged : bool) (q_s q_h : nat) (route : bool)
    (x : fxmss_sf_hash_input) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.router.split.shrincs_post_prf_route_game
    hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.HASH fxmss_sf_hash_input
      ('option (bytes 32))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.shrincs.guard.split.shrincs_route_forge_no_setup :
  forall (hedged : bool) (q_s q_h : nat) (route : bool)
    (candidate : shrincs_message × shrincs_signature) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.shrincs.router.split.shrincs_post_prf_route_game
    hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) candidate 1 answer) = 0%R).

From Shrincs.internal.ssprove.shrincs Require Import router.stateful guard.router_stateful.

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_sign_no_key :
  forall (hedged : bool) (q_s : nat) (request : shrincs_message × 'bool)
    (G : raw_package) (h : heap),
  get_heap h shrincs_stateful_st_loc = None ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_forge_no_key :
  forall (candidate : shrincs_message × shrincs_signature) (G : raw_package) (h : heap),
  get_heap h shrincs_stateful_st_loc = None ->
  Pr_code (code_link (shrincs_stateful_forge_body candidate) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_sign_budget_abort :
  forall (hedged : bool) (q_s : nat) (request : shrincs_message × 'bool)
    (G : raw_package) (h : heap) (st : shrincs_prf_key_table × bytes 48),
  get_heap h shrincs_stateful_st_loc = Some st ->
  get_heap h shrincs_stateful_done_loc = false ->
  (q_s <= get_heap h shrincs_stateful_scnt_loc)%nat ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_hash_budget_abort :
  forall (q_h : nat) (x : fxmss_sf_hash_input) (G : raw_package) (h : heap),
  get_heap h shrincs_stateful_done_loc = false ->
  (q_h <= get_heap h shrincs_stateful_hcnt_loc)%nat ->
  Pr_code (code_link (shrincs_stateful_hash_body q_h x) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_sign_after_forge :
  forall (hedged : bool) (q_s : nat) (request : shrincs_message × 'bool)
    (G : raw_package) (h : heap),
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_hash_after_forge :
  forall (q_h : nat) (x : fxmss_sf_hash_input) (G : raw_package) (h : heap),
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_hash_body q_h x) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_forge_after_forge :
  forall (candidate : shrincs_message × shrincs_signature) (G : raw_package) (h : heap),
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_forge_body candidate) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_gen_twice :
  forall (sp : shrincs_setup) (G : raw_package) (h : heap)
    (st : shrincs_prf_key_table × bytes 48),
  get_heap h shrincs_stateful_st_loc = Some st ->
  Pr_code (code_link (shrincs_stateful_gen_body sp) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_gen_after_forge :
  forall (sp : shrincs_setup) (G : raw_package) (h : heap),
  get_heap h shrincs_stateful_done_loc = true ->
  Pr_code (code_link (shrincs_stateful_gen_body sp) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_sign_invalid :
  forall (hedged : bool) (q_s : nat) (request : shrincs_message × 'bool)
    (G : raw_package) (h : heap) (st : shrincs_prf_key_table × bytes 48),
  get_heap h shrincs_stateful_st_loc = Some st ->
  get_heap h shrincs_stateful_done_loc = false ->
  (get_heap h shrincs_stateful_scnt_loc < q_s)%nat ->
  ~~ fxmss_sf_message_valid request.1 ->
  Pr_code (code_link (shrincs_stateful_sign_body hedged q_s request) G) h =
    Pr_code (ret None)
      (set_heap (set_heap h shrincs_stateful_scnt_loc
        (get_heap h shrincs_stateful_scnt_loc).+1)
        shrincs_stateful_log_loc (request.1 :: get_heap h shrincs_stateful_log_loc))).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_gen_invalid :
  forall (sp : shrincs_setup) (G : raw_package) (h : heap),
  ~~ shrincs_setup_valid sp ->
  Pr_code (code_link (shrincs_stateful_gen_body sp) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateful.shrincs_stateful_gen_invalid_guard :
  forall (hedged : bool) (q_s q_h : nat) (sp : shrincs_setup)
    (G : raw_package) (h : heap),
  ~~ shrincs_setup_valid sp ->
  Pr_code (code_link
    (resolve (shrincs_R_stateful hedged q_s q_h)
      (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp) G) h = Pr_code fail h).
From Shrincs.internal.ssprove.shrincs Require Import router.stateless guard.router_stateless.

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_gen_invalid_guard :
  forall (hedged : bool) (q_s q_h : nat) (sp : shrincs_setup) (G : raw_package) (h : heap),
  ~~ shrincs_setup_valid sp ->
  Pr_code (code_link
    (resolve (shrincs_R_stateless hedged q_s q_h)
      (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_gen_twice :
  forall (sp : shrincs_setup) (G : raw_package) (h : heap) (st : shrincs_prf_state),
  get_heap h shrincs_prf_st_loc = Some st ->
  Pr_code (code_link (shrincs_stateless_gen_body sp) G) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_sign_no_key :
  forall (hedged : bool) (q_s : nat) (request : shrincs_message × 'bool) (G : raw_package) (h : heap),
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (code_link (shrincs_stateless_sign_body hedged q_s request) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_sign_budget_abort :
  forall (hedged : bool) (q_s : nat) (request : shrincs_message × 'bool) (G : raw_package) (h : heap) (st : shrincs_prf_state),
  get_heap h shrincs_prf_st_loc = Some st ->
  get_heap h path_rom.ps_done_loc = false ->
  (q_s <= get_heap h path_rom.ps_scnt_loc)%N ->
  Pr_code (code_link (shrincs_stateless_sign_body hedged q_s request) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_sign_after_forge :
  forall (hedged : bool) (q_s : nat) (request : shrincs_message × 'bool) (G : raw_package) (h : heap),
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (code_link (shrincs_stateless_sign_body hedged q_s request) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_forge_no_key :
  forall (candidate : shrincs_message × shrincs_signature) (G : raw_package) (h : heap),
  get_heap h shrincs_prf_st_loc = None ->
  Pr_code (code_link (shrincs_stateless_check_body candidate) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_forge_after_forge :
  forall (candidate : shrincs_message × shrincs_signature) (G : raw_package) (h : heap),
  get_heap h path_rom.ps_done_loc = true ->
  Pr_code (code_link (shrincs_stateless_check_body candidate) G) h =
    Pr_code fail h).

Check (@Shrincs.internal.ssprove.shrincs.guard.router_stateless.shrincs_stateless_hash_budget_abort :
  forall (hedged : bool) (q_s q_h : nat) (x : fxmss_sf_hash_input) (G : raw_package) (h : heap),
  get_heap h path_rom.ps_done_loc = false ->
  (q_h <= get_heap h path_rom.ps_hcnt_loc)%N ->
  Pr_code (code_link
    (resolve (shrincs_R_stateless hedged q_s q_h)
      (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x) G) h =
    Pr_code fail h).

From Shrincs.internal.ssprove.lib Require Import guard.itsr.
From Shrincs.internal.ssprove.slh Require Import fors.leaf fors.itsr
  guard.fors_leaf guard.fors.

From Shrincs.internal.ssprove.slh Require Import fors.cover guard.cover.

Module Itsr_pins.
Import PackageNotation Shrincs.games.itsr.

Check (Shrincs.internal.ssprove.lib.guard.itsr.itsr_query_bit_free :
  forall (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E}) (q : nat)
    (m : kh_M F) (n : nat) (answer : bool),
  AdvOf (Shrincs.games.itsr.ITSR_game F E g q)
    (guard_calls (IQUERY, (kh_M F, kh_K F)) m n answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.itsr.itsr_check_twice_abort :
  forall (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E}) (q : nat)
    (x : kh_K F × kh_M F) (answer : bool),
  AdvOf (Shrincs.games.itsr.ITSR_game F E g q)
    (guard_calls (ICHECK, (kh_K F × kh_M F, 'bool)) x 2 answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.itsr.itsr_query_after_check_abort :
  forall (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E}) (q : nat)
    (x : kh_K F × kh_M F) (m : kh_M F) (answer : bool),
  AdvOf (Shrincs.games.itsr.ITSR_game F E g q)
    (guard_then (ICHECK, (kh_K F × kh_M F, 'bool)) x
      (IQUERY, (kh_M F, kh_K F)) m erefl answer) = 0%R).

Check (Shrincs.internal.ssprove.lib.guard.itsr.itsr_query_done_abort :
  forall (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E}) (q : nat)
    (b : bool) (m : kh_M F) (h : heap),
  get_heap h (itsr_done_loc) = true ->
  Pr_code (resolve (Shrincs.games.itsr.ITSR_game F E g q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.itsr.itsr_query_budget_abort :
  forall (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E}) (q : nat)
    (b : bool) (m : kh_M F) (h : heap),
  get_heap h (itsr_done_loc) = false ->
  (q <= get_heap h (itsr_count_loc))%N ->
  Pr_code (resolve (Shrincs.games.itsr.ITSR_game F E g q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h).

Check (Shrincs.internal.ssprove.lib.guard.itsr.itsr_check_done_abort :
  forall (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E}) (q : nat)
    (b : bool) (x : kh_K F × kh_M F) (h : heap),
  get_heap h (itsr_done_loc) = true ->
  Pr_code (resolve (Shrincs.games.itsr.ITSR_game F E g q b)
    (ICHECK, (kh_K F × kh_M F, 'bool)) x) h = Pr_code fail h).

(* The concrete instance. *)
Check (Shrincs.internal.ssprove.slh.guard.fors.shrincs_itsr_check_twice_abort :
  forall (q : nat) (x : kh_K shrincs_itsr_khf × kh_M shrincs_itsr_khf)
    (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_itsr_game q)
    (guard_calls (ICHECK,
      (kh_K shrincs_itsr_khf × kh_M shrincs_itsr_khf, 'bool)) x 2 answer) = 0%R).

End Itsr_pins.

Module Fors_pins.
Check (Shrincs.internal.ssprove.slh.guard.fors_leaf.fors_leaf_common_sampler :
  forall (P : fors_leaf.interface) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.slh.fors.leaf.fors_leaf.G_fors_leaf P)
    (guard_calls RUN tt 1 answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors.fors_itsr_common_sampler :
  forall (P : fors_itsr.interface) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.slh.fors.itsr.fors_itsr.G_fors_itsr P)
    (guard_calls RUN tt 1 answer) = 0%R).

End Fors_pins.

Module Cover_pins.

Check (Shrincs.internal.ssprove.slh.guard.cover.slh_cover_sign_no_key :
  forall (acc : slh_acc_fn) (hedged : bool) (q_s : nat) (cm : slh_message)
    (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.fors.cover.slh_cover_game
    acc hedged q_s (fun a w : bool => a && (b && w)))
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1
      answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.cover.slh_cover_check_no_key :
  forall (acc : slh_acc_fn) (hedged : bool) (q_s : nat)
    (x : slh_message × slh_signature) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.fors.cover.slh_cover_game
    acc hedged q_s (fun a w : bool => a && (b && w)))
    (guard_calls (slh_CHECK, (slh_message × slh_signature, 'bool)) x 1
      answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.cover.slh_cover_check_done_abort :
  forall (acc : slh_acc_fn) (hedged : bool) (q_s : nat) (b : bool)
    (x : slh_message × slh_signature) (h : heap),
  get_heap h slh_state_loc <> None ->
  get_heap h slh_done_loc = true ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.slh.fors.cover.slh_cover_game acc hedged q_s
      (fun a w : bool => a && (b && w)))
    (slh_CHECK, (slh_message × slh_signature, 'bool)) x) h =
  Pr_code fail h).

End Cover_pins.

From Shrincs.internal.ssprove.slh Require Import params bridge.model.
From Shrincs.internal.ssprove.slh.sampling Require Import filter.
From Shrincs.internal.ssprove.slh Require Import guard.hypertree.

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_gen_only :
  forall (hedged : bool) (q_s : nat) (K0 K1 : slh_filter) (n : nat) (answer : bool),
  Adv (slh_filtered_game hedged q_s K0) (slh_filtered_game hedged q_s K1)
    (guard_calls (slh_GEN, ('unit, slh_public_key)) tt n answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_sign_only :
  forall (hedged : bool) (q_s : nat) (K0 K1 : slh_filter) (cm : slh_message)
    (n : nat) (answer : bool),
  Adv (slh_filtered_game hedged q_s K0) (slh_filtered_game hedged q_s K1)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm n answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_check_abort_equiv :
  forall (T : choiceType) (K0 K1 : slh_filter)
    (candidate : slh_message × slh_signature) (k : raw_code T) (h : heap),
  Pr_code (bind (slh_filtered_check K0 candidate) (fun _ => k)) h =
  Pr_code (bind (slh_filtered_check K1 candidate) (fun _ => k)) h).

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_check_no_key :
  forall (K : slh_filter) (candidate : slh_message × slh_signature) (h : heap),
  get_heap h slh_state_loc = None ->
  Pr_code (slh_filtered_check K candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_check_after_check :
  forall (K : slh_filter) (candidate : slh_message × slh_signature) (h : heap),
  get_heap h slh_done_loc = true ->
  Pr_code (slh_filtered_check K candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_gen_advof :
  forall (hedged : bool) (q_s : nat) (K : bool -> slh_filter) (n : nat) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.sampling.filter.slh_filtered_game hedged q_s (K b))
    (guard_calls (slh_GEN, ('unit, slh_public_key)) tt n answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_sign_advof :
  forall (hedged : bool) (q_s : nat) (K : bool -> slh_filter) (cm : slh_message)
    (n : nat) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.sampling.filter.slh_filtered_game hedged q_s (K b))
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm n answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.hypertree.slh_filtered_check_no_setup :
  forall (hedged : bool) (q_s : nat) (K : bool -> slh_filter)
    (candidate : slh_message × slh_signature) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.sampling.filter.slh_filtered_game hedged q_s (K b))
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R).

From Shrincs.internal.ssprove.slh Require Import ud.games ud.gen_ideal guard.ud.

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_ud_sign_no_setup :
  forall (hedged : bool) (q_s : nat) (sv : bool -> nat) (V : slh_view_filter)
    (cm : slh_message) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.ud.games.slh_ud_game hedged q_s (sv b) V)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_ud_check_no_setup :
  forall (hedged : bool) (q_s : nat) (sv : bool -> nat) (V : slh_view_filter)
    (candidate : slh_message × slh_signature) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.ud.games.slh_ud_game hedged q_s (sv b) V)
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_ud_batch_gen_twice :
  forall (s : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.slh.ud.gen_ideal.ud_G s)
    (guard_calls (batch_gen, ('unit, batch_output shrincs_thf)) tt 2 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_ud_sign_null :
  forall (s : nat) (hedged : bool) (q_s : nat) (cm : slh_message) (answer : bool),
  Pr_code (slh_ud_sign_body s hedged q_s cm ;; ret answer) empty_heap = distr.dnull).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_ud_check_null :
  forall (s : nat) (V : slh_view_filter) (candidate : slh_message × slh_signature)
    (answer : bool),
  Pr_code (slh_ud_check s V candidate ;; ret answer) empty_heap = distr.dnull).

From Shrincs.internal.ssprove.slh Require Import ud.final.

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_p_sign_no_setup :
  forall (hedged : bool) (q_s : nat) (V : slh_view_filter)
    (cm : slh_message) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.ud.final.slh_p_game hedged q_s b V)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_p_check_no_setup :
  forall (hedged : bool) (q_s : nat) (V : slh_view_filter)
    (candidate : slh_message × slh_signature) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.ud.final.slh_p_game hedged q_s b V)
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_ud_final_batch_gen_twice :
  forall (answer : bool),
  AdvOf Shrincs.internal.ssprove.slh.ud.final.ud_fG
    (guard_calls (batch_gen, ('unit, batch_output shrincs_thf)) tt 2 answer) = 0%R).

From Shrincs.internal.ssprove.slh Require Import ud.pre.

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_pk_sign_no_setup :
  forall (hedged : bool) (q_s : nat) (K : bool -> slh_filter)
    (cm : slh_message) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.ud.pre.slh_pk_game hedged q_s true (K b))
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_pk_check_no_setup :
  forall (hedged : bool) (q_s : nat) (K : bool -> slh_filter)
    (candidate : slh_message × slh_signature) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.ud.pre.slh_pk_game hedged q_s true (K b))
    (guard_calls (slh_CHECK, ((slh_message × slh_signature), 'bool))
      candidate 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.slh.guard.ud.slh_filtered_check_null :
  forall (K : slh_filter) (candidate : slh_message * slh_signature) (answer : bool),
  Pr_code (slh_filtered_check K candidate ;; ret answer) empty_heap = distr.dnull).

Module Acc_pins.

From Shrincs.internal.ssprove.slh Require Import fors.cover fors.cover_ideal.

Check (Shrincs.internal.ssprove.slh.guard.cover.slh_acc_sign_no_key :
  forall (acc : bool -> slh_acc_fn) (hedged : bool) (q_s : nat)
    (cm : slh_message) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.fors.cover_ideal.slh_acc_game
    (acc b) hedged q_s)
    (guard_calls (slh_SIGN, (slh_message, 'option slh_signature)) cm 1
      answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.cover.slh_acc_check_no_key :
  forall (acc : bool -> slh_acc_fn) (hedged : bool) (q_s : nat)
    (x : slh_message × slh_signature) (answer : bool),
  AdvOf (fun b : bool => Shrincs.internal.ssprove.slh.fors.cover_ideal.slh_acc_game
    (acc b) hedged q_s)
    (guard_calls (slh_CHECK, (slh_message × slh_signature, 'bool)) x 1
      answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.cover.slh_acc_check_done_abort :
  forall (acc : slh_acc_fn) (hedged : bool) (q_s : nat)
    (x : slh_message × slh_signature) (h : heap),
  get_heap h slh_state_loc <> None ->
  get_heap h slh_done_loc = true ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.slh.fors.cover_ideal.slh_acc_game acc hedged q_s)
    (slh_CHECK, (slh_message × slh_signature, 'bool)) x) h =
  Pr_code fail h).

End Acc_pins.
From Shrincs.internal.ssprove.lib Require Import guard.dspr.

Check (@Shrincs.internal.ssprove.lib.guard.dspr.dspr_query_common :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat)
    (x : th_T T × dspr.node) (n : nat) (answer : bool),
  AdvOf (Shrincs.games.dspr.DSPR_game
    T encode target_class p)
    (guard_calls (dspr.DQUERY, (th_T T × dspr.node, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.dspr.dspr_reveal_common :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p n : nat) (answer : bool),
  AdvOf (Shrincs.games.dspr.DSPR_game
    T encode target_class p)
    (guard_calls (dspr.DGETPP, ('unit, th_PP T)) tt n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.dspr.dspr_eval_common :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat)
    (x : th_T T × th_M T) (n : nat) (answer : bool),
  AdvOf (Shrincs.games.dspr.DSPR_game
    T encode target_class p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.dspr.dspr_check_no_setup :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat)
    (x : 'nat × 'bool) (answer : bool),
  AdvOf (Shrincs.games.dspr.DSPR_game
    T encode target_class p)
    (guard_calls (dspr.DCHECK, ('nat × 'bool, 'bool)) x 1 answer) = 0%R).

From Shrincs.internal.ssprove.lib Require Import guard.open_pre.

Check (@Shrincs.internal.ssprove.lib.guard.open_pre.open_pre_query_common :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.G_open_pre
    T encode target_class p ts)
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OQUERY, ('unit, 'list (th_N T))) tt n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.open_pre.open_pre_reveal_common :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.G_open_pre
    T encode target_class p ts)
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OREVEAL, ('unit, th_PP T)) tt n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.open_pre.open_pre_open_common :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (j n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.G_open_pre
    T encode target_class p ts)
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OOPEN, ('nat, dspr.node)) j n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.open_pre.open_pre_eval_common :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (x : th_T T × th_M T) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.G_open_pre
    T encode target_class p ts)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.open_pre.open_pre_check_no_setup :
  forall (T : thf) (encode : dspr.node -> th_M T)
    (target_class : th_T T -> bool) (p : nat) (ts : seq (th_T T))
    (x : 'nat × dspr.node) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.G_open_pre
    T encode target_class p ts)
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OCHECK, ('nat × dspr.node, 'bool)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.lib.guard.open_pre.open_pre_check_opened :
  forall (T : thf) (encode : dspr.node -> th_M T) (ts : seq (th_T T))
    (b : bool) (candidate : 'nat × dspr.node) (h : heap),
  candidate.1 \in get_heap h Shrincs.internal.ssprove.lib.games.open_pre.open_pre.opened_loc ->
  Pr_code (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.check_body T encode ts b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.lib.guard.open_pre.open_pre_check_done :
  forall (T : thf) (encode : dspr.node -> th_M T) (ts : seq (th_T T))
    (b : bool) (candidate : 'nat × dspr.node) (h : heap),
  get_heap h Shrincs.internal.ssprove.lib.games.open_pre.open_pre.done_loc = true ->
  Pr_code (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.check_body T encode ts b candidate) h = Pr_code fail h).

From Shrincs.internal.ssprove.slh Require Import guard.fors_dspr.

Module Fors_dspr_pins.
Check (Shrincs.internal.ssprove.slh.guard.fors_dspr.fors_dspr_query_common :
  forall (p : nat) (x : th_T (shrincs_thf) × dspr.node) (n : nat)
    (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_fors_dspr_game p)
    (guard_calls (dspr.DQUERY, (th_T (shrincs_thf) × dspr.node,
      th_N (shrincs_thf))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors_dspr.fors_dspr_reveal_common :
  forall (p : nat) (n : nat) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_fors_dspr_game p)
    (guard_calls (dspr.DGETPP, ('unit, th_PP (shrincs_thf))) tt n answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors_dspr.fors_dspr_eval_common :
  forall (p : nat) (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (n : nat)
    (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_fors_dspr_game p)
    (guard_calls (EVAL, (th_T (shrincs_thf) × th_M (shrincs_thf),
      th_N (shrincs_thf))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors_dspr.fors_dspr_check_no_setup :
  forall (p : nat) (x : 'nat × 'bool) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_fors_dspr_game p)
    (guard_calls (dspr.DCHECK, ('nat × 'bool, 'bool)) x 1 answer) = 0%R).
End Fors_dspr_pins.

From Shrincs.internal.ssprove.slh Require Import fors.sim guard.fors_open_pre.

Module Fors_open_pre_pins.
Check (Shrincs.internal.ssprove.slh.guard.fors_open_pre.fors_open_pre_query_common :
  forall (n : nat) (answer : bool),
  AdvOf Shrincs.internal.ssprove.slh.fors.sim.fors_open_pre
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OQUERY, ('unit, 'list (th_N (shrincs_thf))))
      tt n answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors_open_pre.fors_open_pre_reveal_common :
  forall (n : nat) (answer : bool),
  AdvOf Shrincs.internal.ssprove.slh.fors.sim.fors_open_pre
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OREVEAL, ('unit, th_PP (shrincs_thf)))
      tt n answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors_open_pre.fors_open_pre_open_common :
  forall (j n : nat) (answer : bool),
  AdvOf Shrincs.internal.ssprove.slh.fors.sim.fors_open_pre
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OOPEN, ('nat, dspr.node)) j n answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors_open_pre.fors_open_pre_eval_common :
  forall (x : th_T (shrincs_thf) × th_M (shrincs_thf)) (n : nat)
    (answer : bool),
  AdvOf Shrincs.internal.ssprove.slh.fors.sim.fors_open_pre
    (guard_calls (EVAL, (th_T (shrincs_thf) × th_M (shrincs_thf),
      th_N (shrincs_thf))) x n answer) = 0%R).

Check (Shrincs.internal.ssprove.slh.guard.fors_open_pre.fors_open_pre_check_no_setup :
  forall (x : 'nat × dspr.node) (answer : bool),
  AdvOf Shrincs.internal.ssprove.slh.fors.sim.fors_open_pre
    (guard_calls (Shrincs.internal.ssprove.lib.games.open_pre.open_pre.OCHECK, ('nat × dspr.node, 'bool)) x 1 answer)
    = 0%R).
End Fors_open_pre_pins.

(* Classical random-oracle protocol guards and public instances. *)

Module Rom_pins.
From Shrincs.internal.ssprove.rom.guard Require
  dspr instances prf smpre smpre_cached smtcr smtcr_shadow smud smud_shadow tcrx.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(* dspr guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_hash_bit_independent :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q n : nat)
    (x : dspr_rom.hash_input T) (answer : bool),
  AdvOf (Shrincs.games.dspr_rom.DSPR_rom T encode C p q) (guard_calls (dspr_rom.HASH,
    (dspr_rom.hash_input T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_prefix_bit_independent :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (o : opsig),
  fhas (dspr_rom.I_DSPR_prefix T) o ->
  forall x : src o,
  resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q true) o x = resolve
    (Shrincs.games.dspr_rom.DSPR_rom T encode C p q false) o x).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_prefix_done_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (b : bool) (o : opsig),
  fhas (dspr_rom.I_DSPR_prefix T) o ->
  forall (x : src o) (h : heap), get_heap h dspr.done_loc = true ->
  Pr_code (resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q b) o x) h = Pr_code
    fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_query_class_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (b : bool) (t : th_T T) (x : dspr.node) (h : heap),
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q b) (dspr.DQUERY,
    (th_T T × dspr.node, th_N T)) ( t, x)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_query_phase_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (b : bool) (t : (th_T T)) (x : dspr.node) (h : heap),
  get_heap h dspr.revealed_loc = true ->
  Pr_code (resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q b) (dspr.DQUERY,
    (th_T T × dspr.node, th_N T)) ( t, x)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_query_cap_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (b : bool) (t : (th_T T)) (x : dspr.node) (h : heap),
  p <= size (get_heap h (dspr.tweaks_loc T)) ->
  Pr_code (resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q b) (dspr.DQUERY,
    (th_T T × dspr.node, th_N T)) ( t, x)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_query_duplicate_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (b : bool) (t : (th_T T)) (x : dspr.node) (h : heap),
  t \in get_heap h (dspr.tweaks_loc T) ->
  Pr_code (resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q b) (dspr.DQUERY,
    (th_T T × dspr.node, th_N T)) ( t, x)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_eval_class_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (b : bool) (t : th_T T) (m : (th_M T)) (h : heap),
  C t ->
  Pr_code (resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q b) (EVAL, (th_T T ×
    th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_hash_budget_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat)
    (b : bool) (z : src (dspr_rom.HASH, (dspr_rom.hash_input T, th_N T))) (h : heap),
  q <= get_heap h dspr_rom.count_loc ->
  Pr_code (resolve (Shrincs.games.dspr_rom.DSPR_rom T encode C p q b) (dspr_rom.HASH,
    (dspr_rom.hash_input T, th_N T)) z) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_check_done_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (q : nat) (b : bool)
    (candidate : nat * bool) (h : heap),
  get_heap h dspr.done_loc = true ->
  Pr_code (dspr_rom.check_body T encode q b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_check_phase_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (q : nat) (b : bool)
    (candidate : nat * bool) (h : heap),
  get_heap h dspr.revealed_loc = false ->
  Pr_code (dspr_rom.check_body T encode q b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_check_seed_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (q : nat) (b : bool)
    (candidate : nat * bool) (h : heap),
  get_heap h (dspr.pp_loc T) = None ->
  Pr_code (dspr_rom.check_body T encode q b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_check_missing_target :
  forall (T : thf) (encode : dspr.node -> th_M T) (q : nat) (b : bool)
    (candidate : nat * bool) (h : heap) (pp : (th_PP T)),
  get_heap h dspr.done_loc = false ->
  get_heap h dspr.revealed_loc = true ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  get_heap h (dspr.targets_loc T) candidate.1 = None ->
  Pr_code (dspr_rom.check_body T encode q b candidate) h = Pr_code (ret false) (set_heap
    h dspr.done_loc true)).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_check_budget_abort :
  forall (T : thf) (encode : dspr.node -> th_M T) (q : nat) (b : bool)
    (candidate : nat * bool) (h : heap) (pp : (th_PP T)) (t : (th_T T)) (x : dspr.node),
  get_heap h dspr.done_loc = false ->
  get_heap h dspr.revealed_loc = true ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  get_heap h (dspr.targets_loc T) candidate.1 = Some (t, x) ->
  q <= get_heap h dspr_rom.count_loc ->
  Pr_code (dspr_rom.check_body T encode q b candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.dspr.dspr_rom_check_charged :
  forall (T : thf) (encode : dspr.node -> th_M T) (q : nat) (b : bool)
    (candidate : nat * bool) (h : heap) (pp : (th_PP T)) (t : (th_T T)) (x : dspr.node),
  get_heap h dspr.done_loc = false ->
  get_heap h dspr.revealed_loc = true ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  get_heap h (dspr.targets_loc T) candidate.1 = Some (t, x) ->
  get_heap h dspr_rom.count_loc < q ->
  Pr_code (dspr_rom.check_body T encode q b candidate) h = Pr_code (sp ←
    dspr_rom.has_second_preimage T encode pp t x ;; ret (if b then sp == candidate.2
    else sp)) (set_heap (set_heap h dspr.done_loc true) dspr_rom.count_loc (get_heap h
    dspr_rom.count_loc).+1)).

(* instances guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_smtcr_rom_hash_bit_independent :
  forall (C : tweak -> bool) (p q n : nat) (x : smtcr_rom.hash_input shrincs_thf)
    (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_smtcr_rom_game C p q) (guard_calls (smtcr_rom.HASH,
    (smtcr_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_smpre_rom_hash_bit_independent :
  forall (C : tweak -> bool) (p q n : nat) (x : smud_rom.hash_input shrincs_thf)
    (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_smpre_rom_game C p q) (guard_calls (smpre_rom.HASH,
    (smud_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_smud_rom_hash_bit_independent :
  forall (C : tweak -> bool) (p q n : nat) (x : smud_rom.hash_input shrincs_thf)
    (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_smud_rom_game C p q) (guard_calls (smud_rom.HASH,
    (smud_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_prf_rom_hash_bit_independent :
  forall (p q n : nat) (x : prf_rom.hash_input shrincs_khf_prf) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_prf_rom_game p q) (guard_calls (prf_rom.HASH,
    (prf_rom.hash_input shrincs_khf_prf, kh_N shrincs_khf_prf)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_prf_msg_rom_hash_bit_independent :
  forall (p q n : nat) (x : prf_rom.hash_input shrincs_khf_prf_msg) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_prf_msg_rom_game p q) (guard_calls (prf_rom.HASH,
    (prf_rom.hash_input shrincs_khf_prf_msg, kh_N shrincs_khf_prf_msg)) x n answer) =
    0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_tcrx_rom_hash_bit_independent :
  forall (C : tweak -> bool) (partner : tweak -> tweak) (p q n : nat)
    (x : tcrx_rom.hash_input shrincs_thf) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_tcrx_rom_game C partner p q) (guard_calls
    (tcrx_rom.HASH, (tcrx_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) =
    0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.fxmss_tcrx_rom_hash_bit_independent :
  forall (p q n : nat) (x : tcrx_rom.hash_input shrincs_thf) (answer : bool),
  AdvOf (Shrincs.schemes.fxmss_tcrx_rom_game p q) (guard_calls (tcrx_rom.HASH,
    (tcrx_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_fors_dspr_rom_hash_bit_independent :
  forall (p q n : nat) (x : dspr_rom.hash_input shrincs_thf) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_fors_dspr_rom_game p q) (guard_calls (dspr_rom.HASH,
    (dspr_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) = 0%R).

(* prf guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.prf.prf_rom_query_budget_abort :
  forall (F : khf) (b : bool) (p q : nat) (m : kh_M F) (h : heap),
  p <= size (get_heap h (prf_qs_loc F)) ->
  Pr_code (resolve (Shrincs.games.prf_rom.PRF_rom F p q b) (FQUERY, (kh_M F, kh_N F)) m)
    h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.prf.prf_rom_query_duplicate_abort :
  forall (F : khf) (b : bool) (p q : nat) (m : kh_M F) (h : heap),
  m \in get_heap h (prf_qs_loc F) ->
  Pr_code (resolve (Shrincs.games.prf_rom.PRF_rom F p q b) (FQUERY, (kh_M F, kh_N F)) m)
    h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.prf.prf_rom_hash_budget_abort :
  forall (F : khf) (b : bool) (p q : nat) (x : prf_rom.hash_input F) (h : heap),
  q <= get_heap h prf_rom.count_loc ->
  Pr_code (resolve (Shrincs.games.prf_rom.PRF_rom F p q b) (prf_rom.HASH,
    (prf_rom.hash_input F, kh_N F)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.prf.prf_rom_query_zero_budget :
  forall (F : khf) (q : nat) (m : kh_M F) (answer : bool),
  AdvOf (Shrincs.games.prf_rom.PRF_rom F 0 q) (guard_calls (FQUERY, (kh_M F, kh_N F)) m
    1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.prf.prf_rom_hash_zero_budget :
  forall (F : khf) (p : nat) (x : prf_rom.hash_input F) (answer : bool),
  AdvOf (Shrincs.games.prf_rom.PRF_rom F p 0) (guard_calls (prf_rom.HASH,
    (prf_rom.hash_input F, kh_N F)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.prf.prf_rom_hash_bit_independent :
  forall (F : khf) (p q n : nat) (x : prf_rom.hash_input F) (answer : bool),
  AdvOf (Shrincs.games.prf_rom.PRF_rom F p q) (guard_calls (prf_rom.HASH,
    (prf_rom.hash_input F, kh_N F)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.prf.prf_shadow_hash_bit_independent :
  forall (F : khf) (p q n : nat) (x : prf_rom.hash_input F) (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.prf_shadow.prf_shadow.prf_shadow_game F p q)
    (guard_calls (prf_rom.HASH,
    (prf_rom.hash_input F, kh_N F)) x n answer) = 0%R).

(* smpre guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (h : heap),
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (PQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (t : src (PQUERY, (th_T T, th_N T))) (h : heap),
  get_heap h pre_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (PQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (t : src (PQUERY, (th_T T, th_N T))) (h : heap),
  get_heap h pre_rev_loc = false ->
  p <= size (get_heap h (pre_tws_loc T)) ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (PQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : (th_T T)) (h : heap),
  get_heap h pre_rev_loc = false ->
  t \in get_heap h (pre_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (PQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_check_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : (th_M T))
    (h : heap),
  get_heap h pre_rev_loc = false ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (PCHECK, ('nat × th_M
    T, 'bool)) (j, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_check_missing_target :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : (th_M T))
    (h : heap),
  get_heap h pre_rev_loc = true ->
  get_heap h (pre_tgts_loc T) j = None ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (PCHECK, ('nat × th_M
    T, 'bool)) (j, m)) h = Pr_code (ret false) h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_check_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : (th_M T))
    (h : heap) (pp : (th_PP T)) (t : (th_T T)) (y : (th_M T)),
  get_heap h pre_rev_loc = true ->
  get_heap h (pre_pp_loc T) = Some pp ->
  get_heap h (pre_tgts_loc T) j = Some (t, y) ->
  q <= get_heap h smpre_rom.pre_count_loc ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (PCHECK, ('nat × th_M
    T, 'bool)) (j, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_eval_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T)
    (m : (th_M T)) (h : heap),
  C t ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (EVAL, (th_T T × th_M
    T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (x : src (smpre_rom.HASH, (smud_rom.hash_input T, th_N T))) (h : heap),
  q <= get_heap h smpre_rom.pre_count_loc ->
  Pr_code (resolve (Shrincs.games.smpre_rom.SMPRE_rom T C p q b) (smpre_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_rom_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (p q n : nat)
    (x : src (smpre_rom.HASH, (smud_rom.hash_input T, th_N T))) (answer : bool),
  AdvOf (Shrincs.games.smpre_rom.SMPRE_rom T C p q) (guard_calls (smpre_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smpre.smpre_shadow_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (p q : nat) (a : bool) (n : nat)
    (x : src (smpre_rom.HASH, (smud_rom.hash_input T, th_N T))) (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.smpre_shadow.smpre_shadow.smpre_shadow_game T C p q a)
    (guard_calls
    (smpre_rom.HASH, (smud_rom.hash_input T, th_N T)) x n answer) = 0%R).

(* smpre_cached guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (h : heap),
  ~~ C t ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (PQUERY, (th_T T,
    th_N T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (t : src (PQUERY, (th_T T, th_N T))) (h : heap),
  get_heap h ud_rev_loc = true ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (PQUERY, (th_T T,
    th_N T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (t : src (PQUERY, (th_T T, th_N T))) (h : heap),
  get_heap h ud_rev_loc = false ->
  p <= size (get_heap h (ud_tws_loc T)) ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (PQUERY, (th_T T,
    th_N T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : (th_T T)) (h : heap),
  get_heap h ud_rev_loc = false ->
  t \in get_heap h (ud_tws_loc T) ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (PQUERY, (th_T T,
    th_N T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_check_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : (th_M T))
    (h : heap),
  get_heap h ud_rev_loc = false ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (PCHECK, ('nat ×
    th_M T, 'bool)) (j, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_check_missing_target :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : (th_M T))
    (h : heap),
  get_heap h ud_rev_loc = true ->
  get_heap h (smpre_cached.smpre_cached.targets_loc T) j = None ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (PCHECK, ('nat ×
    th_M T, 'bool)) (j, m)) h = Pr_code (ret false) h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_check_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : (th_M T))
    (h : heap) (pp : (th_PP T)) (t : (th_T T)) (y : (th_N T)),
  get_heap h ud_rev_loc = true ->
  get_heap h (ud_pp_loc T) = Some pp ->
  get_heap h (smpre_cached.smpre_cached.targets_loc T) j = Some (t, y) ->
  q <= get_heap h smud_rom.count_loc ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (PCHECK, ('nat ×
    th_M T, 'bool)) (j, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_eval_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T)
    (m : (th_M T)) (h : heap),
  C t ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (EVAL, (th_T T ×
    th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (x : src (smpre_rom.HASH, (smud_rom.hash_input T, th_N T))) (h : heap),
  q <= get_heap h smud_rom.count_loc ->
    Pr_code (resolve (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p
    q b) (smpre_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_cached_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (p q n : nat)
    (x : src (smpre_rom.HASH, (smud_rom.hash_input T, th_N T))) (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.smpre_cached.smpre_cached.SMPRE_cached T C p q)
    (guard_calls (smpre_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smpre_cached.smpre_shadow_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (p q : nat) (a : bool) (n : nat)
    (x : src (smpre_rom.HASH, (smud_rom.hash_input T, th_N T))) (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.smpre_shadow.smpre_shadow.smpre_shadow_game T C p q a)
    (guard_calls
    (smpre_rom.HASH, (smud_rom.hash_input T, th_N T)) x n answer) = 0%R).

(* smtcr guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (m : th_M T)
    (h : heap),
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (games.smtcr.TQUERY,
    (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (m : th_M T)
    (h : heap),
  get_heap h games.smtcr.tcr_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (games.smtcr.TQUERY,
    (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (m : th_M T)
    (h : heap),
  get_heap h games.smtcr.tcr_rev_loc = false ->
  p <= size (get_heap h (games.smtcr.tcr_tws_loc T)) ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (games.smtcr.TQUERY,
    (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (m : th_M T)
    (h : heap),
  get_heap h games.smtcr.tcr_rev_loc = false ->
  t \in get_heap h (games.smtcr.tcr_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (games.smtcr.TQUERY,
    (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_eval_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (m : th_M T)
    (h : heap),
  C t ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (EVAL, (th_T T × th_M
    T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (x : smtcr_rom.hash_input T) (h : heap),
  q <= get_heap h smtcr_rom.count_loc ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (smtcr_rom.HASH,
    (smtcr_rom.hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (q : nat) (t : th_T T) (m : th_M T)
    (answer : bool),
  AdvOf (Shrincs.games.smtcr_rom.SMTCR_rom T C 0 q) (guard_calls (games.smtcr.TQUERY,
    (th_T T × th_M T, th_N T)) (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (p : nat) (x : smtcr_rom.hash_input T)
    (answer : bool),
  AdvOf (Shrincs.games.smtcr_rom.SMTCR_rom T C p 0) (guard_calls (smtcr_rom.HASH,
    (smtcr_rom.hash_input T, th_N T)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (p q n : nat) (x : smtcr_rom.hash_input T)
    (answer : bool),
  AdvOf (Shrincs.games.smtcr_rom.SMTCR_rom T C p q) (guard_calls (smtcr_rom.HASH,
    (smtcr_rom.hash_input T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_check_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : th_M T) (h : heap),
  get_heap h games.smtcr.tcr_rev_loc = false ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (games.smtcr.CHECK,
    ('nat × th_M T, 'bool)) (j, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_check_missing :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m : th_M T) (h : heap),
  get_heap h games.smtcr.tcr_rev_loc = true ->
  get_heap h (games.smtcr.tcr_tgts_loc T) j = None ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (games.smtcr.CHECK,
    ('nat × th_M T, 'bool)) (j, m)) h = Pr_code (ret false) h).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr.smtcr_rom_check_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q j : nat) (m m0 : th_M T)
    (t : th_T T) (h : heap),
  get_heap h games.smtcr.tcr_rev_loc = true ->
  get_heap h (games.smtcr.tcr_tgts_loc T) j = Some (t, m0) ->
  q <= get_heap h smtcr_rom.count_loc ->
  Pr_code (resolve (Shrincs.games.smtcr_rom.SMTCR_rom T C p q b) (games.smtcr.CHECK,
    ('nat × th_M T, 'bool)) (j, m)) h = Pr_code fail h).

(* smtcr_shadow guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.smtcr_shadow.shadow_tcr_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (real : bool) (q : nat) (t : th_T T)
    (m : th_M T) (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.smtcr_shadow.smtcr_shadow.shadow_game T C 0 q real)
    (guard_calls (TQUERY, (th_T
    T × th_M T, th_N T)) (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smtcr_shadow.shadow_tcr_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (real : bool) (p : nat)
    (x : smtcr_rom.hash_input T) (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.smtcr_shadow.smtcr_shadow.shadow_game T C p 0 real)
    (guard_calls
    (smtcr_rom.HASH, (smtcr_rom.hash_input T, th_N T)) x 1 answer) = 0%R).

(* smud guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (h : heap),
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.smud_rom.SMUD_rom T C p q b) (UQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (h : heap),
  get_heap h ud_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.smud_rom.SMUD_rom T C p q b) (UQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (h : heap),
  get_heap h ud_rev_loc = false ->
  p <= size (get_heap h (ud_tws_loc T)) ->
  Pr_code (resolve (Shrincs.games.smud_rom.SMUD_rom T C p q b) (UQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (h : heap),
  get_heap h ud_rev_loc = false ->
  t \in get_heap h (ud_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.smud_rom.SMUD_rom T C p q b) (UQUERY, (th_T T, th_N
    T)) t) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_eval_class_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat) (t : th_T T) (m : th_M T)
    (h : heap),
  C t ->
  Pr_code (resolve (Shrincs.games.smud_rom.SMUD_rom T C p q b) (EVAL, (th_T T × th_M T,
    th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (b : bool) (p q : nat)
    (x : smud_rom.hash_input T) (h : heap),
  q <= get_heap h smud_rom.count_loc ->
  Pr_code (resolve (Shrincs.games.smud_rom.SMUD_rom T C p q b) (smud_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (q : nat) (t : th_T T) (answer : bool),
  AdvOf (Shrincs.games.smud_rom.SMUD_rom T C 0 q) (guard_calls (UQUERY, (th_T T, th_N
    T)) t 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (p : nat) (x : smud_rom.hash_input T)
    (answer : bool),
  AdvOf (Shrincs.games.smud_rom.SMUD_rom T C p 0) (guard_calls (smud_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (p q n : nat) (x : smud_rom.hash_input T)
    (answer : bool),
  AdvOf (Shrincs.games.smud_rom.SMUD_rom T C p q) (guard_calls (smud_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smud.smud_rom_query_after_reveal :
  forall (T : thf) (C : th_T T -> bool) (p q : nat) (t : th_T T) (answer : bool),
  AdvOf (Shrincs.games.smud_rom.SMUD_rom T C p q) (guard_then (UGETPP, ('unit, th_PP T))
    tt (UQUERY, (th_T T, th_N T)) t erefl answer) = 0%R).

(* smud_shadow guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.smud_shadow.shadow_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (q : nat) (t : th_T T) (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.smud_shadow.smud_shadow.shadow_game T C 0 q)
    (guard_calls (UQUERY, (th_T T,
    th_N T)) t 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.smud_shadow.shadow_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (p : nat) (x : smud_rom.hash_input T)
    (answer : bool),
    AdvOf (Shrincs.internal.ssprove.rom.smud_shadow.smud_shadow.shadow_game T C p 0)
    (guard_calls (smud_rom.HASH,
    (smud_rom.hash_input T, th_N T)) x 1 answer) = 0%R).

(* tcrx guards. *)

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q : nat) (t : th_T T) (m : th_M T) (h : heap),
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XQUERY,
    (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q : nat) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx.tcrx_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XQUERY,
    (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q : nat) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx.tcrx_rev_loc = false ->
  p <= size (get_heap h (tcrx.tcrx_tws_loc T)) ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XQUERY,
    (th_T T × th_M T, th_N T)) ( t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q : nat) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx.tcrx_rev_loc = false ->
  t \in get_heap h (tcrx.tcrx_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XQUERY,
    (th_T T × th_M T, th_N T)) ( t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_eval_class_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q : nat) (t : th_T T) (m : th_M T) (h : heap),
  C t ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (EVAL, (th_T T ×
    th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q : nat) (x : tcrx_rom.hash_input T) (h : heap),
  q <= get_heap h tcrx_rom.count_loc ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx_rom.HASH,
    (tcrx_rom.hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (q : nat)
    (t : th_T T) (m : th_M T) (answer : bool),
  AdvOf (Shrincs.games.tcrx_rom.TCRX_rom T C partner 0 q) (guard_calls (tcrx.XQUERY,
    (th_T T × th_M T, th_N T)) (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (p : nat)
    (x : tcrx_rom.hash_input T) (answer : bool),
  AdvOf (Shrincs.games.tcrx_rom.TCRX_rom T C partner p 0) (guard_calls (tcrx_rom.HASH,
    (tcrx_rom.hash_input T, th_N T)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (p q n : nat)
    (x : tcrx_rom.hash_input T) (answer : bool),
  AdvOf (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q) (guard_calls (tcrx_rom.HASH,
    (tcrx_rom.hash_input T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_query_partner_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q : nat) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx.tcrx_rev_loc = false ->
  partner t \in get_heap h (tcrx.tcrx_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XQUERY,
    (th_T T × th_M T, th_N T)) ( t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_check_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q j : nat) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx.tcrx_rev_loc = false ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XCHECK,
    ('nat × (th_T T × th_M T), 'bool)) ( j, (t, m))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_check_seed_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q j : nat) (t : th_T T) (m : th_M T) (h : heap),
  get_heap h tcrx.tcrx_rev_loc = true ->
  get_heap h (tcrx.tcrx_pp_loc T) = None ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XCHECK,
    ('nat × (th_T T × th_M T), 'bool)) ( j, (t, m))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.tcrx.tcrx_rom_check_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (partner : th_T T -> th_T T) (b : bool)
    (p q j : nat) (pp : (th_PP T)) (t t0 : th_T T) (m m0 : th_M T) (h : heap),
  get_heap h tcrx.tcrx_rev_loc = true ->
  get_heap h (tcrx.tcrx_pp_loc T) = Some pp ->
  get_heap h (tcrx.tcrx_tgts_loc T) j = Some (t0, m0) ->
  C t && ((t == t0) || (t == partner t0)) && (m != m0) ->
  q <= get_heap h tcrx_rom.count_loc ->
  Pr_code (resolve (Shrincs.games.tcrx_rom.TCRX_rom T C partner p q b) (tcrx.XCHECK,
    ('nat × (th_T T × th_M T), 'bool)) ( j, (t, m))) h = Pr_code fail h).

End Rom_pins.

Module Itsr_rom_pins.

From Shrincs.internal.ssprove.rom.guard Require itsr itsr_trace instances.

Import PackageNotation games.itsr itsr_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_query_bit_free :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (m : kh_M F) (n : nat) (answer : bool),
  AdvOf (Shrincs.games.itsr_rom.ITSR_rom F E parse p q)
    (guard_calls (IQUERY, (kh_M F, kh_K F)) m n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_hash_bit_free :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (x : hash_input F) (n : nat) (answer : bool),
  AdvOf (Shrincs.games.itsr_rom.ITSR_rom F E parse p q)
    (guard_calls (HASH, (hash_input F, kh_N F)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_query_done_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (b : bool) (m : kh_M F) (h : heap),
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (Shrincs.games.itsr_rom.ITSR_rom F E parse p q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_query_budget_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (b : bool) (m : kh_M F) (h : heap),
  get_heap h itsr_done_loc = false ->
  (p <= get_heap h itsr_count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.itsr_rom.ITSR_rom F E parse p q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_check_done_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (Shrincs.games.itsr_rom.ITSR_rom F E parse p q b)
    (ICHECK, (hash_input F, 'bool)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_hash_done_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve (Shrincs.games.itsr_rom.ITSR_rom F E parse p q b)
    (HASH, (hash_input F, kh_N F)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_check_budget_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.itsr_rom.ITSR_rom F E parse p q b)
    (ICHECK, (hash_input F, 'bool)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_hash_budget_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.itsr_rom.ITSR_rom F E parse p q b)
    (HASH, (hash_input F, kh_N F)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr.itsr_rom_check_zero_budget :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (p : nat)
    (x : hash_input F) (answer : bool),
  AdvOf (Shrincs.games.itsr_rom.ITSR_rom F E parse p 0)
    (guard_calls (ICHECK, (hash_input F, 'bool)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_query_bit_free :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (m : kh_M F) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q)
    (guard_calls (IQUERY, (kh_M F, kh_K F)) m n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_hash_bit_free :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (x : hash_input F) (n : nat) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q)
    (guard_calls (HASH, (hash_input F, kh_N F)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_query_done_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (b : bool) (m : kh_M F) (h : heap),
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_query_budget_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (b : bool) (m : kh_M F) (h : heap),
  get_heap h itsr_done_loc = false ->
  (p <= get_heap h itsr_count_loc)%nat ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q b)
    (IQUERY, (kh_M F, kh_K F)) m) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_check_done_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q b)
    (ICHECK, (hash_input F, 'bool)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_hash_done_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  get_heap h itsr_done_loc = true ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q b)
    (HASH, (hash_input F, kh_N F)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_check_budget_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q b)
    (ICHECK, (hash_input F, 'bool)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_hash_budget_abort :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p q : nat)
    (b : bool) (x : hash_input F) (h : heap),
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve
    (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p q b)
    (HASH, (hash_input F, kh_N F)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.itsr_trace.trace_check_zero_budget :
  forall (F : khf) (E : ordType)
    (parse : kh_M F -> kh_N F -> {fset E}) (frozen : bool) (p : nat)
    (x : hash_input F) (answer : bool),
  AdvOf (Shrincs.internal.ssprove.rom.itsr_trace.itsr_trace.trace_game F E parse frozen p 0)
    (guard_calls (ICHECK, (hash_input F, 'bool)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.instances.shrincs_itsr_rom_hash_bit_independent :
  forall (p q n : nat)
    (x : itsr_rom.hash_input shrincs_itsr_khf) (answer : bool),
  AdvOf (Shrincs.schemes.shrincs_itsr_rom_game p q)
    (guard_calls (itsr_rom.HASH,
      (itsr_rom.hash_input shrincs_itsr_khf, kh_N shrincs_itsr_khf))
      x n answer) = 0%R).

End Itsr_rom_pins.

Module stcrp_rom_pins.
From Shrincs.internal.ssprove.rom.guard Require stcrp_rom.
Import PackageNotation games.smtcr games.stcrp games.stcrp_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
    (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
    (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc T)))%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
    (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  get_heap h tcr_rev_loc = false ->
  t \in get_heap h (tcr_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
    (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (x : hash_input T) (h : heap),
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_check_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q j : nat) (m : Mb) (ctr : nat) (h : heap),
  get_heap h tcr_rev_loc = false ->
  Pr_code (resolve (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_check_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q j : nat) (t : th_T T)
    (m m0 : Mb) (ctr i0 : nat) (h : heap),
  get_heap h tcr_rev_loc = true ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m0 i0).1 && C (enc t m ctr).1 && (m != m0) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (q : nat) (t : th_T T) (m : Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap 0 q)
    (guard_calls (SQUERY, (th_T T × Mb, th_N T × 'nat)) (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (p : nat) (x : hash_input T) (answer : bool),
  AdvOf (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_rom.stcrp_rom_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (p q n : nat) (x : hash_input T) (answer : bool),
  AdvOf (Shrincs.games.stcrp_rom.STCRP_rom T C Mb enc prp cap p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R).

End stcrp_rom_pins.

Module stcrp_option_rom_pins.
From Shrincs.internal.ssprove.rom.guard Require stcrp_option_rom.
Import PackageNotation games.smtcr games.stcrp_option games.stcrp_option_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc T)))%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : Mb) (h : heap),
  get_heap h tcr_rev_loc = false ->
  anchor t \in get_heap h (tcr_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (x : hash_input T) (h : heap),
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_check_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q j : nat) (m : Mb) (ctr : nat) (h : heap),
  get_heap h tcr_rev_loc = false ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_check_seed_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q j : nat) (m : Mb) (ctr : nat) (h : heap),
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = None ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_check_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q j : nat) (pp : th_PP T) (t : th_T T)
    (m m0 : Mb) (ctr i0 : nat) (h : heap),
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m0 i0).1 && C (enc t m ctr).1 && (m != m0) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_eval_class_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (b : bool) (p q : nat) (t : th_T T) (m : th_M T) (h : heap),
  C t ->
  Pr_code (resolve (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (q : nat) (t : th_T T) (m : Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap 0 q)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (p : nat) (x : hash_input T) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.stcrp_option_rom.stcrp_option_rom_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    (p q n : nat) (x : hash_input T) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R).

End stcrp_option_rom_pins.

Module Grind_shadow_pins.
From Shrincs.internal.ssprove.rom.guard Require grind_shadow.
From Shrincs.internal.ssprove.rom Require smtcr_shadow grind_shadow.
Import PackageNotation games.stcrp_option_rom
  Shrincs.internal.ssprove.rom.grind_shadow.grind_shadow.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.rom.guard.grind_shadow.shadow_grind_query_zero_budget :
  forall (T : thf) (Mb : choice_type)
  (decode : Shrincs.internal.ssprove.rom.smtcr_shadow.smtcr_shadow.row_input T -> option (th_T T * Mb))
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (real : bool)
    q (t : th_T T) (m : Mb) answer,
  AdvOf (Shrincs.internal.ssprove.rom.grind_shadow.grind_shadow.shadow_game T Mb decode C anchor enc prp cap 0 q real)
    (guard_calls (stcrp_option.SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.grind_shadow.shadow_grind_hash_zero_budget :
  forall (T : thf) (Mb : choice_type)
  (decode : Shrincs.internal.ssprove.rom.smtcr_shadow.smtcr_shadow.row_input T -> option (th_T T * Mb))
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (real : bool)
    p (x : hash_input T) answer,
  AdvOf (Shrincs.internal.ssprove.rom.grind_shadow.grind_shadow.shadow_game T Mb decode C anchor enc prp cap p 0 real)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R).

End Grind_shadow_pins.

Module Grind_instance_pins.
From Shrincs.internal.ssprove.rom.guard Require grind_instances.
Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.rom.guard.grind_instances.wots_c_grind_rom_hash_bit_independent :
  forall q n
    (x : games.stcrp_rom.hash_input shrincs_thf) answer,
  AdvOf (Shrincs.schemes.wots_c_grind_rom_game q)
    (guard_calls (games.stcrp_rom.HASH, (games.stcrp_rom.hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.rom.guard.grind_instances.fxmss_grind_rom_hash_bit_independent :
  forall p q n
    (x : games.stcrp_option_rom.hash_input shrincs_thf) answer,
  AdvOf (Shrincs.schemes.fxmss_grind_rom_game p q)
    (guard_calls (games.stcrp_option_rom.HASH,
      (games.stcrp_option_rom.hash_input shrincs_thf, th_N shrincs_thf)) x n answer) = 0%R).

End Grind_instance_pins.

Module Suf_experiment_pins.
Require Shrincs.internal.ssprove.suf.guard.experiment.
From Shrincs.internal.ssprove.suf Require games.
Import PackageNotation Shrincs.games.path_rom Shrincs.games.path_rom.logged
  Shrincs.internal.ssprove.suf.games.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.suf.guard.experiment.forge_false :
  forall S accept candidate h,
  dfst (Pr_code (forge_body S accept false candidate) h) true = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.resolve_forge :
  forall S accept q_s q_h bit candidate,
  resolve (val (experiment S accept q_s q_h bit))
    (mkopsig FORGE (ps_Msg S × ps_Sig S) 'bool) candidate =
  forge_body S accept bit candidate).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.ideal_zero :
  forall S accept q_s q_h LA c vc,
  Pr' (canonical_forger S LA c vc ∘
    experiment S accept q_s q_h false)%sep true = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.advantage_success :
  forall S accept q_s q_h LA c vc,
  AdvOf (experiment S accept q_s q_h) (canonical_forger S LA c vc) =
  Pr' (canonical_forger S LA c vc ∘
    experiment S accept q_s q_h true)%sep true).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.forge_ignore :
  forall S accept candidate (T : choice_type) (c : raw_code T),
  bind (forge_body S accept true candidate) (fun _ => c) =
  bind (forge_body S accept false candidate) (fun _ => c)).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.terminal_no_key :
  forall S accept bit candidate (T : choiceType)
    (k : bool -> raw_code T) h,
  get_heap h (ps_st_loc S) = None ->
  Pr_code (bind (forge_body S accept bit candidate) k) h = distr.dnull).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.experiment_calls :
  forall (S : path_rom_scheme) (q_s q_h : nat)
    accept (o : opsig) (x : src o) n answer,
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.games.path_rom.logged.experiment S accept q_s q_h)
    (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.suf_calls :
  forall (S : path_rom_scheme) (q_s q_h : nat)
    (o : opsig) (x : src o) n answer,
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.games.path_rom.SUF_game S q_s q_h)
    (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.same_calls :
  forall (S : path_rom_scheme) (q_s q_h : nat)
    (o : opsig) (x : src o) n answer,
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.internal.ssprove.suf.games.SAME_game S q_s q_h)
    (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.logged_calls :
  forall (S : path_rom_scheme) (q_s q_h : nat)
    (o : opsig) (x : src o) n answer,
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.internal.ssprove.suf.games.EUCMA_logged_game S q_s q_h)
    (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.sign_budget_abort :
  forall (S : path_rom_scheme) (q_s : nat) (q : ps_Msg S × 'bool) h st,
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (q_s <= get_heap h ps_scnt_loc)%nat ->
  Pr_code (sign_with_log S q_s q) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.sign_domain_refusal :
  forall (S : path_rom_scheme) (q_s : nat) (q : ps_Msg S × 'bool) h st,
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (get_heap h ps_scnt_loc < q_s)%nat ->
  ~~ ps_message_valid S q.1 ->
  Pr_code (sign_with_log S q_s q) h =
    Pr_code (ret None)
      (set_heap (set_heap h ps_scnt_loc (get_heap h ps_scnt_loc).+1)
        (ps_log_loc S) (q.1 :: get_heap h (ps_log_loc S)))).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.forge_after_forge :
  forall (S : path_rom_scheme) accept bit candidate h,
  get_heap h ps_done_loc = true ->
  Pr_code (forge_body S accept bit candidate) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.forge_filter :
  forall S accept candidate h,
  dfst (Pr_code (forge_body S accept true candidate) h) true =
  if accept (get_heap h (ps_log_loc S)) (get_heap h (returned_loc S)) candidate
  then dfst (Pr_code (check_body S (fun _ _ _ => true) candidate) h) true
  else 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.suf_replay :
  forall S candidate h,
  candidate \in get_heap h (returned_loc S) ->
  dfst (Pr_code (forge_body S (suf_fresh S) true candidate) h) true = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.same_replay :
  forall S candidate h,
  candidate \in get_heap h (returned_loc S) ->
  dfst (Pr_code (forge_body S (same_fresh S) true candidate) h) true = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.experiment.same_unattempted :
  forall S (candidate : ps_Msg S × ps_Sig S) h,
  candidate.1 \notin get_heap h (ps_log_loc S) ->
  dfst (Pr_code (forge_body S (same_fresh S) true candidate) h) true = 0%R).

End Suf_experiment_pins.

Module Suf_shrincs_pins.
Require Shrincs.internal.ssprove.suf.guard.shrincs.
Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.suf.guard.shrincs.shrincs_suf_calls :
  forall (hedged : bool) (q_s q_h : nat) (o : opsig) (x : src o) n answer,
  fhas (path_rom.I_EUCMA (shrincs_rom_scheme hedged)) o ->
  AdvOf (Shrincs.schemes.shrincs_suf_game hedged q_s q_h)
    (guard_calls o x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.shrincs.shrincs_same_calls :
  forall (hedged : bool) (q_s q_h : nat) (o : opsig) (x : src o) n answer,
  fhas (path_rom.I_EUCMA (shrincs_rom_scheme hedged)) o ->
  AdvOf (Shrincs.internal.ssprove.suf.instances.shrincs_same_game hedged q_s q_h)
    (guard_calls o x n answer) = 0%R).

End Suf_shrincs_pins.

Module Suf_hybrid_pins.
Require Shrincs.internal.ssprove.suf.guard.hybrids.
From Shrincs.internal.ssprove.fxmss Require Import games leaf.opening
  leaf.known_message_game.
From Shrincs.internal.ssprove.slh Require Import games fors.cover.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_known.
From Shrincs.internal.ssprove.suf.sl Require Import recheck cases.
Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.logged_keyed_forge_ignore :
  forall accept hedged q_s q_h c answer,
  AdvOf (Shrincs.internal.ssprove.suf.prf_games.shrincs_logged_keyed accept hedged q_s q_h)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) c 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.logged_sampledkey_forge_ignore :
  forall accept hedged q_s q_h c answer,
  AdvOf (Shrincs.internal.ssprove.suf.prf_games.shrincs_logged_sampledkey accept hedged q_s q_h)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) c 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.logged_post_prf_forge_ignore :
  forall accept hedged q_s q_h route c answer,
  AdvOf (Shrincs.internal.ssprove.suf.prf_games.shrincs_logged_post_prf accept hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) c 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.sf_randomized_no_key :
  forall P Q (fresh : bool -> sf_freshness) cm sg answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sf_games.sf_randomized P Q (fresh b))
    (guard_calls shrincs_fxmss_forge_op (cm, sg) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.sf_reprogrammed_no_key :
  forall P Q (fresh : bool -> sf_freshness) cm sg answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sf_games.sf_reprogrammed P Q (fresh b))
    (guard_calls shrincs_fxmss_forge_op (cm, sg) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.sf_preassigned_no_key :
  forall P Q (filter : bool) (keep : bool -> sf_filter)
    (fresh : bool -> sf_freshness) cm sg answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sf_games.sf_preassigned P Q (fresh b) filter (keep b))
    (guard_calls shrincs_fxmss_forge_op (cm, sg) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.sf_known_no_key :
  forall (gate : bool -> sf_leaf_gate) q answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sf_known.sf_known (gate b))
    (guard_calls (known_message_check, (leaf_opening_opening, 'bool))
      q 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.sf_seed_game_no_key :
  forall (gate : bool -> sf_leaf_gate) q answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sf_seed.sf_seed_game (gate b))
    (guard_calls (known_message_check, (leaf_opening_opening, 'bool))
      q 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.sf_prepared_no_key :
  forall gate (stage : bool -> nat) q answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sf_prepared.sf_prepared gate (stage b))
    (guard_calls (known_message_check, (leaf_opening_opening, 'bool))
      q 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.slh_filtered_with_no_key :
  forall (allow : bool -> slh_freshness) hedged q_s K c answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sl.filtered.slh_filtered_with (allow b) hedged q_s K)
    (guard_calls slh_check_op c 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.slh_position_game_no_key :
  forall (allow : bool -> slh_freshness) hedged q_s s V
    c answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sl.ud.slh_position_game (allow b) hedged q_s s V)
    (guard_calls slh_check_op c 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.slh_world_game_no_key :
  forall (allow : bool -> slh_freshness) hedged q_s bit V
    c answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sl.world.slh_world_game (allow b) hedged q_s bit V)
    (guard_calls slh_check_op c 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.slh_key_game_no_key :
  forall (allow : bool -> slh_freshness) hedged q_s K c answer,
  AdvOf (fun b =>
    Shrincs.internal.ssprove.suf.sl.world.slh_key_game (allow b) hedged q_s K)
    (guard_calls slh_check_op c 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.hybrids.slh_strong_cover_no_key :
  forall hedged q_s c answer,
  AdvOf (fun b =>
    if b then Shrincs.internal.ssprove.suf.sl.ladder.slh_strong_cover hedged q_s
    else slh_cover_game slh_strong_acc hedged q_s (fun _ _ => false))
    (guard_calls slh_check_op c 1 answer) = 0%R).

End Suf_hybrid_pins.

Module Strong_grind_pins.
Require Shrincs.internal.ssprove.suf.guard.grind.concrete.
Import PackageNotation Shrincs.games.stcrp_option.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_query_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    (x : th_T T × Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_query_over_budget :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    (x : th_T T × Mb) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      x p.+1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_check_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    (x : 'nat × (Mb × 'nat)) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p)
    (guard_calls (SCHECK, ('nat × (Mb × 'nat), 'bool)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_reveal_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p)
    (guard_calls (SGETPP, ('unit, th_PP T)) tt 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_eval_no_setup :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    (x : th_T T × th_M T) (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p)
    (guard_calls (EVAL, (th_T T × th_M T, th_N T)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_query_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    b t m h,
  get_heap h stcr_option_rev_loc = true ->
  Pr_code (resolve
    (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_query_budget_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    b t m h,
  get_heap h stcr_option_rev_loc = false ->
  (p <= size (get_heap h (stcr_option_tws_loc T)))%N ->
  Pr_code (resolve
    (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_query_anchor_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    b t m h,
  anchor t \in get_heap h (stcr_option_tws_loc T) ->
  Pr_code (resolve
    (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_query_after_reveal_phase_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    (t : th_T T) (m : Mb)
    (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p)
    (guard_then (SGETPP, ('unit, th_PP T)) tt
      (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      (t, m) erefl answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_check_seed_abort :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    b j m ctr h,
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc T) = None ->
  Pr_code (resolve
    (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_check_alias :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    b j t m0 i0 m ctr pp h,
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  enc t m ctr = enc t m0 i0 ->
  Pr_code (resolve
    (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret false) h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.concrete.stcrp_option_strong_check_collision :
  forall (T : thf) (target_class : th_T T -> bool)
  (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat)
    b j t m0 i0 m ctr pp h,
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  target_class (enc t m0 i0).1 && target_class (enc t m ctr).1 ->
  enc t m ctr != enc t m0 i0 ->
  th_eval T pp (enc t m0 i0).1 (enc t m0 i0).2 =
    th_eval T pp (enc t m ctr).1 (enc t m ctr).2 ->
  Pr_code (resolve
    (Shrincs.games.stcrp_option_strong.STCRP_option_strong_game
      T target_class Mb anchor enc prp cap p b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret b) h).

End Strong_grind_pins.

Module Strong_grind_rom_pins.
Require Shrincs.internal.ssprove.suf.guard.grind.rom.
Import PackageNotation Shrincs.games.smtcr Shrincs.games.stcrp_option
  Shrincs.games.stcrp_option_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_query_class_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q t m h,
  ~~ C t ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_query_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q t m h,
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_query_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q t m h,
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc T)))%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_query_duplicate_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q t m h,
  get_heap h tcr_rev_loc = false ->
  anchor t \in get_heap h (tcr_tws_loc T) ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_hash_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q x h,
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_check_phase_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q j m ctr h,
  get_heap h tcr_rev_loc = false ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_check_seed_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q j m ctr h,
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = None ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_check_budget_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q j pp t m m0 ctr i0 h,
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_eval_class_abort :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q t m h,
  C t ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_query_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    q t m (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap 0 q)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_hash_zero_budget :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    p x (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_hash_bit_independent :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    p q n x (answer : bool),
  AdvOf (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_check_alias :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q j t m0 i0 m ctr pp h,
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  enc t m ctr = enc t m0 i0 ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret false) h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.rom.stcrp_option_strong_rom_check_cached_collision :
  forall (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat)
    b p q j t m0 i0 m ctr pp h y,
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0) ->
  (get_heap h count_loc < q)%nat ->
  getm (get_heap h (map_loc T))
    ((pp, (enc t m ctr).1), (enc t m ctr).2) = Some y ->
  getm (get_heap h (map_loc T))
    ((pp, (enc t m0 i0).1), (enc t m0 i0).2) = Some y ->
  Pr_code (resolve (Shrincs.games.stcrp_option_strong_rom.STCRP_option_strong_rom
      T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret b) (set_heap h count_loc (get_heap h count_loc).+1)).

End Strong_grind_rom_pins.

Module Strong_grind_instance_pins.
Require Shrincs.internal.ssprove.suf.guard.grind.fxmss.
Import PackageNotation Shrincs.games.stcrp_option Shrincs.games.stcrp_option_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_query_no_setup :
  forall (p : nat) x answer,
  AdvOf (Shrincs.schemes.fxmss_grind_strong_game p)
    (guard_calls (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_query_over_budget :
  forall (p : nat) x answer,
  AdvOf (Shrincs.schemes.fxmss_grind_strong_game p)
    (guard_calls (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) x p.+1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_check_no_setup :
  forall (p : nat) x answer,
  AdvOf (Shrincs.schemes.fxmss_grind_strong_game p)
    (guard_calls (SCHECK, ('nat × (bytes 32 × 'nat), 'bool)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_reveal_no_setup :
  forall (p : nat) answer,
  AdvOf (Shrincs.schemes.fxmss_grind_strong_game p)
    (guard_calls (SGETPP, ('unit, th_PP shrincs_thf)) tt 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_eval_no_setup :
  forall (p : nat) x answer,
  AdvOf (Shrincs.schemes.fxmss_grind_strong_game p)
    (guard_calls (EVAL, (th_T shrincs_thf × th_M shrincs_thf,
      th_N shrincs_thf)) x 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_query_phase_abort :
  forall (p : nat) b t m h,
  get_heap h stcr_option_rev_loc = true ->
  Pr_code (resolve (Shrincs.schemes.fxmss_grind_strong_game p b)
    (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_query_budget_abort :
  forall (p : nat) b t m h,
  get_heap h stcr_option_rev_loc = false ->
  (p <= size (get_heap h (stcr_option_tws_loc shrincs_thf)))%nat ->
  Pr_code (resolve (Shrincs.schemes.fxmss_grind_strong_game p b)
    (SQUERY, (th_T shrincs_thf × bytes 32,
      'option (th_N shrincs_thf × 'nat))) (t, m)) h = Pr_code fail h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_query_after_reveal_phase_abort :
  forall (p : nat) t m answer,
  AdvOf (Shrincs.schemes.fxmss_grind_strong_game p)
    (guard_then (SGETPP, ('unit, th_PP shrincs_thf)) tt
      (SQUERY, (th_T shrincs_thf × bytes 32,
        'option (th_N shrincs_thf × 'nat))) (t, m) erefl answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_rom_hash_bit_independent :
  forall (p : nat) q n x answer,
  AdvOf (Shrincs.schemes.fxmss_grind_strong_rom_game p q)
    (guard_calls (HASH, (hash_input shrincs_thf, th_N shrincs_thf))
      x n answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_check_wrap :
  forall (p : nat) b j t m i pp h,
  get_heap h stcr_option_rev_loc = true ->
  get_heap h (stcr_option_pp_loc shrincs_thf) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc shrincs_thf (bytes 32))) j =
    Some (t, (m, i)) ->
  Pr_code (resolve (Shrincs.schemes.fxmss_grind_strong_game p b)
    (SCHECK, ('nat × (bytes 32 × 'nat), 'bool))
    (j, (m, (i + wots_c_counter_max)%nat))) h = Pr_code (ret false) h).

Check (@Shrincs.internal.ssprove.suf.guard.grind.fxmss.fxmss_grind_strong_rom_check_wrap :
  forall (p : nat) b q j t m i pp h,
  get_heap h smtcr.tcr_rev_loc = true ->
  get_heap h (smtcr.tcr_pp_loc shrincs_thf) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc shrincs_thf (bytes 32))) j =
    Some (t, (m, i)) ->
  Pr_code (resolve (Shrincs.schemes.fxmss_grind_strong_rom_game p q b)
    (SCHECK, ('nat × (bytes 32 × 'nat), 'bool))
    (j, (m, (i + wots_c_counter_max)%nat))) h = Pr_code (ret false) h).

End Strong_grind_instance_pins.

Module Strong_grind_shadow_pins.
Require Shrincs.internal.ssprove.suf.guard.grind.shadow.
From Shrincs.internal.ssprove.rom Require Import smtcr_shadow.
Import PackageNotation Shrincs.games.stcrp_option_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Check (@Shrincs.internal.ssprove.suf.guard.grind.shadow.shadow_grind_strong_query_zero_budget :
  forall (T : thf) (Mb : choice_type)
  (decode : smtcr_shadow.row_input T -> option (th_T T * smtcr_shadow.row_input T))
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (real : bool)
    q (t : th_T T) (m : Mb) answer,
  AdvOf (Shrincs.internal.ssprove.suf.grind.shadow.strong_shadow.shadow_game
    T Mb decode C anchor enc prp cap 0 q real)
    (guard_calls (stcrp_option.SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      (t, m) 1 answer) = 0%R).

Check (@Shrincs.internal.ssprove.suf.guard.grind.shadow.shadow_grind_strong_hash_zero_budget :
  forall (T : thf) (Mb : choice_type)
  (decode : smtcr_shadow.row_input T -> option (th_T T * smtcr_shadow.row_input T))
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (real : bool)
    p (x : hash_input T) answer,
  AdvOf (Shrincs.internal.ssprove.suf.grind.shadow.strong_shadow.shadow_game
    T Mb decode C anchor enc prp cap p 0 real)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R).

End Strong_grind_shadow_pins.
