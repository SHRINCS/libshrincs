(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_tape_certificate

    Every fixed full-output tape is a supported completion of the empty
    lazy table. Consequently, each injective m-pull certificate costs at
    most 2^(-128m), even conditional on all full digest outputs. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer games.open_pre.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability byte_sampling.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_history itsr_state itsr_slot_kernel itsr_tapes
  itsr_tape_bridge itsr_frozen itsr_numeric itsr_certificate
  itsr_adaptive_certificate completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_history itsr_state
  itsr_slot_kernel itsr_tapes itsr_tape_bridge itsr_frozen itsr_numeric
  itsr_certificate itsr_adaptive_certificate
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Module itsr_tape_certificate.

Lemma uniform_finite_support (X : finType) (x : X) :
  x \in dinsupp (drat (enum X) : {distr X / Axioms.R}).
Proof.
rewrite in_dinsupp uniform_finite_point invr_eq0 pnatr_eq0 -lt0n.
apply/card_gt0P; by exists x.
Qed.

Lemma initial_tape_support p q us vs :
  set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs) \in
  dinsupp (complete_heap shrincs_itsr_khf (all_slots p q) empty_heap).
Proof.
rewrite initial_heap_law.
apply: (dlet_dinsupp (uniform_finite_support _ us)).
rewrite -in_dinsupp.
apply: (dlet_dinsupp (uniform_finite_support _ vs)).
by rewrite dunit1E eqxx oner_eq0.
Qed.

Lemma initial_frozen_state p q us vs : frozen_state shrincs_itsr_khf p q
  (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs)).
Proof.
exists empty_heap; split.
- exact: state_invariant_empty.
- exact: initial_tape_support.
Qed.

Lemma itsr_key_point k : Pr_fst (kh_dK shrincs_itsr_khf) k = inv_pow2 128.
Proof.
change (Pr_fst (dBytes 16) k = inv_pow2 128).
have he := sample_tuple_byte_uniform dByte byte_sampler_uniform dBytes erefl
  (fun n => erefl) 16 k.
have hp : ((2^8)^16)%nat = (2^128)%nat := esym (expnM 2 8 16).
change (Pr_fst (dBytes 16) k = (((2^8)^16)%nat)%:R^-1) in he.
by rewrite hp in he.
Qed.

Lemma fixed_tape_pull_bound (E : ordType)
    (parse : kh_M shrincs_itsr_khf -> kh_N shrincs_itsr_khf -> {fset E}) p q b us vs
    (I : finType) (idx tau : I -> nat) (htau : injective tau)
    (L : Locations) (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf))
    (A : choiceType) (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c) :
  (\dlet_(out <- completed_run
    (code_link c (trace_game shrincs_itsr_khf E parse true p q b))
    (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs)))
    dunit (pull_certificate I idx tau (get_heap out.2 pulls_loc))) true <=
      inv_pow2 128 ^+ #|I|.
Proof.
apply: (adaptive_pull_bound shrincs_itsr_khf E parse (dBytes_lossless 32)
  (dBytes_lossless 16) I idx tau (inv_pow2 128) (inv_pow2_ge0 128) htau _
  L sepL p q b A c vc).
- move=> k; by rewrite itsr_key_point.
- split; first exact: initial_frozen_state.
  apply: pull_history_put; try exact erefl.
  exact: pull_history_empty.
- by rewrite get_set_heap_neq // get_empty_heap.
Qed.

End itsr_tape_certificate.
