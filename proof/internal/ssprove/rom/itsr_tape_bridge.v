(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_tape_bridge

    The public random-oracle game has exactly the output law of the
    trace game initialized with independent full-output digest functions. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import byte_sampling.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_state itsr_slot_kernel itsr_tapes itsr_adaptive itsr_erasure
  itsr_coverage_probability completion completed_kernel heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_state
  itsr_slot_kernel itsr_tapes.
#[local] Open Scope package_scope.

Module itsr_tape_bridge.

Lemma initial_heap_law p q :
  complete_heap shrincs_itsr_khf (all_slots p q) empty_heap =
  \dlet_(us <- (drat (enum [the finType of {ffun 'I_q -> 32.-tuple byte_fin}]) :
    {distr {ffun 'I_q -> 32.-tuple byte_fin} / Axioms.R}))
  \dlet_(vs <- (drat (enum [the finType of {ffun 'I_p -> 32.-tuple byte_fin}]) :
    {distr {ffun 'I_p -> 32.-tuple byte_fin} / Axioms.R}))
    dunit (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs)).
Proof.
rewrite /complete_heap get_empty_heap initial_tape_law dmarginE dlet_dlet_ext.
apply: eq_dlet => us; rewrite dlet_dlet_ext.
apply: eq_dlet => vs.
by rewrite dlet_unit_ext.
Qed.

Lemma erase_output (A : choiceType) (f : heap -> heap) (mu : {distr (A * heap) / Axioms.R}) :
  dfst (dmargin (tw_pair f) mu) = dfst mu.
Proof. by rewrite itsr_margin_comp. Qed.

Lemma public_tape_output (E : ordType)
    (parse : kh_M shrincs_itsr_khf -> kh_N shrincs_itsr_khf -> {fset E}) p q b
    (L : Locations) (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf))
    (A : choiceType) (c : raw_code A) (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c) :
  dfst (completed_run (code_link c (ITSR_rom shrincs_itsr_khf E parse p q b)) empty_heap) =
  \dlet_(us <- (drat (enum [the finType of {ffun 'I_q -> 32.-tuple byte_fin}]) :
    {distr {ffun 'I_q -> 32.-tuple byte_fin} / Axioms.R}))
  \dlet_(vs <- (drat (enum [the finType of {ffun 'I_p -> 32.-tuple byte_fin}]) :
    {distr {ffun 'I_p -> 32.-tuple byte_fin} / Axioms.R}))
    dfst (completed_run (code_link c (trace_game shrincs_itsr_khf E parse true p q b))
      (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs))).
Proof.
have he := itsr_erasure.erase_adaptive shrincs_itsr_khf E parse p q b L sepL c vc empty_heap.
rewrite /itsr_erasure.erase erase_heap_empty in he.
rewrite he erase_output.
rewrite (itsr_adaptive.adaptive_output shrincs_itsr_khf E parse (dBytes_lossless 32)
  p q b L sepL A c vc empty_heap (state_invariant_empty shrincs_itsr_khf p q)).
rewrite initial_heap_law dlet_dlet_ext.
apply: eq_dlet => us; rewrite dlet_dlet_ext.
apply: eq_dlet => vs.
by rewrite dlet_unit_ext.
Qed.

End itsr_tape_bridge.
