(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_adaptive

    Completion of the full-output tape commutes with arbitrary adaptive
    code, including its aborted executions. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_state itsr_slots itsr_slot_kernel itsr_control itsr_queries itsr_checks
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_state
  itsr_slot_kernel itsr_control itsr_queries itsr_checks.
#[local] Open Scope package_scope.

Module itsr_adaptive.
Section Adaptive.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Lemma oracle_state (hd : LosslessCode (kh_dN F)) p q b o (x : src o) :
  fhas (I_ITSR_rom F) o ->
  completed_preserves (state_invariant F p q)
    (resolve (trace_game F E parse false p q b) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve; exact: query_state.
- rewrite check_resolve; exact: check_state.
- rewrite hash_resolve; exact: hash_state.
Qed.

Lemma oracle_kernel (hd : LosslessCode (kh_dN F)) p q b o (x : src o) h :
  fhas (I_ITSR_rom F) o -> state_invariant F p q h ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h)
    completed_run (resolve (trace_game F E parse true p q b) o x) h') =
  lift_heap (complete_heap F (all_slots p q))
    (completed_run (resolve (trace_game F E parse false p q b) o x) h).
Proof.
move=> ho hi; fmap_invert ho.
- rewrite !query_resolve; exact: query_kernel.
- rewrite !check_resolve; exact: check_kernel.
- rewrite !hash_resolve; exact: hash_kernel.
Qed.

Lemma private_state_put (L : Locations) (sepL : fseparate L (itsr_trace.locations F))
    p q h (l : Location) (v : l) :
  fhas L l -> state_invariant F p q h -> state_invariant F p q (set_heap h l v).
Proof.
move=> hl hi.
have hn := notin_has_separate _ _ _ hl sepL.
move: hn; rewrite /itsr_trace.locations domm_union in_fsetU negb_or
  /itsr_rom.locations /ghost_locations !domm_mkfmap !inE !negb_or /=.
move=> /andP [/and5P [hlog hic hdone hmap hcount] /and5P [horig htape hpull hcand hwon]].
apply: state_invariant_put hi; by rewrite eq_sym.
Qed.

Lemma private_tape (L : Locations) (sepL : fseparate L (itsr_trace.locations F))
    (l : Location) : fhas L l -> l.1 != (tape_loc F).1.
Proof.
move=> hl; have hn := notin_has_separate _ _ _ hl sepL.
move: hn; rewrite /itsr_trace.locations domm_union in_fsetU negb_or
  /itsr_rom.locations /ghost_locations !domm_mkfmap !inE !negb_or /=.
by move=> /andP [_ /and5P [_ ht _ _ _]].
Qed.

Lemma adaptive_completion (hd : LosslessCode (kh_dN F)) p q b
    (L : Locations) (sepL : fseparate L (itsr_trace.locations F))
    (A : choiceType) (c : raw_code A) (vc : ValidCode L (I_ITSR_rom F) c) h :
  state_invariant F p q h ->
  (\dlet_(h' <- complete_heap F (all_slots p q) h)
    completed_run (code_link c (trace_game F E parse true p q b)) h') =
  lift_heap (complete_heap F (all_slots p q))
    (completed_run (code_link c (trace_game F E parse false p q b)) h).
Proof.
move=> hi.
eapply completed_kernel_link with (Inv := state_invariant F p q) (L := L)
  (I := I_ITSR_rom F).
- move=> s l hl; exact: complete_heap_get (private_tape L sepL l hl).
- move=> s l v hl; exact: complete_heap_put (private_tape L sepL l hl).
- move=> s l v hl hs; exact: (private_state_put L sepL p q s l v hl hs).
- move=> o x ho s hs; exact: (oracle_kernel hd p q b o x s ho hs).
- move=> o x ho; exact: (oracle_state hd p q b o x ho).
- exact vc.
- exact hi.
Qed.

Lemma adaptive_state (hd : LosslessCode (kh_dN F)) p q b
    (L : Locations) (sepL : fseparate L (itsr_trace.locations F))
    (A : choiceType) (c : raw_code A) (vc : ValidCode L (I_ITSR_rom F) c) :
  completed_preserves (state_invariant F p q)
    (code_link c (trace_game F E parse false p q b)).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h hi; exact: (private_state_put L sepL p q h l v hl hi).
- move=> o ho x; exact: (oracle_state hd p q b o x ho).
Qed.

Lemma complete_output (hd : LosslessCode (kh_dN F)) js (A : choiceType)
    (mu : {distr (A * heap) / Axioms.R}) :
  dfst (lift_heap (complete_heap F js) mu) = dfst mu.
Proof.
rewrite /lift_heap dfst_dlet_commut [RHS]dmarginE.
apply: eq_dlet => out.
rewrite dmarginE dlet_dmargin_ext /= /complete_heap dlet_dmargin_ext.
exact: itsr_complete_constant.
Qed.

Lemma adaptive_output (hd : LosslessCode (kh_dN F)) p q b
    (L : Locations) (sepL : fseparate L (itsr_trace.locations F))
    (A : choiceType) (c : raw_code A) (vc : ValidCode L (I_ITSR_rom F) c) h :
  state_invariant F p q h ->
  dfst (completed_run (code_link c (trace_game F E parse false p q b)) h) =
  \dlet_(h' <- complete_heap F (all_slots p q) h)
    dfst (completed_run (code_link c (trace_game F E parse true p q b)) h').
Proof.
move=> hi; rewrite -dfst_dlet_commut (adaptive_completion hd p q b L sepL A c vc h hi).
by rewrite complete_output.
Qed.

End Adaptive.
End itsr_adaptive.
