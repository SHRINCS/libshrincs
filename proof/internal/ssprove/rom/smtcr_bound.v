(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_bound

    The completed shadow execution has bad-event probability at most q/N. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_phase smtcr_numeric
  smtcr_preservation smtcr_seed_kernel smtcr_deferred smtcr_cost smtcr_seed_cost
  smtcr_oracle_cost smud_bound completion completed_invariant completed_kernel
  completed_potential.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Bound.
Context (T : thf) (C : th_T T -> bool) (p q : nat).
Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (N : nat) (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).

Definition bound_inv h : Prop := state_inv T C h /\ phase_inv T h /\ numeric T q h.

Lemma bound_inv_empty : bound_inv empty_heap.
Proof.
split; first exact: state_inv_empty.
split.
- by rewrite /phase_inv !get_empty_heap.
- by rewrite /numeric !get_empty_heap; split.
Qed.

Lemma deferred_bad_le (L : Locations) (sep : fseparate L (locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMTCR_rom T) c) :
  (\dlet_(out <- completed_run (code_link c (shadow_game T C p q false false)) empty_heap)
    dmargin (bad T) (defer_seed T out.2)) true <= q%:R / N%:R.
Proof.
have hf l (hl : fhas L l) l' (hl' : fhas (locations T) l') : l.1 != l'.1.
{ have hn := notin_has_separate _ _ _ hl sep.
  apply/negP => /eqP he.
  move/negP: hn; apply.
  rewrite he; exact: fhas_in hl'. }
have he0 : cost T q N empty_heap = q%:R / N%:R by [].
rewrite -he0.
eapply (completed_potential_link (shadow_game T C p q false false)
  (I_SMTCR_rom T) L bound_inv (cost T q N)
  (fun h => dmargin (bad T) (defer_seed T h)) _ _ _ _ _ _ c vc empty_heap).
exact: bound_inv_empty.
Unshelve.
- exact: cost_nonnegative.
- move=> h [hi [hp hn]].
  exact: (deferred_bad_cost T q N hN encPP injPP unifPP h hp hn).
- move=> h l v hl [hi [hp hn]]; split.
  + apply: (state_inv_put T C h l v _ hi).
    move=> l' hl'; rewrite eq_sym; exact: (hf l hl l' hl').
  + split.
    * apply: phase_put hp.
      -- apply: (hf l hl tcr_rev_loc); by rewrite /locations; fmap_solve.
      -- apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
      -- apply: (hf l hl hit_loc); by rewrite /locations; fmap_solve.
    * apply: numeric_put hn.
      -- apply: (hf l hl (seeds_loc T)); by rewrite /locations; fmap_solve.
      -- apply: (hf l hl count_loc); by rewrite /locations; fmap_solve.
- move=> h l v hl; apply: cost_put.
  + apply: (hf l hl tcr_rev_loc); by rewrite /locations; fmap_solve.
  + apply: (hf l hl count_loc); by rewrite /locations; fmap_solve.
  + apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl (seeds_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl hit_loc); by rewrite /locations; fmap_solve.
- move=> o x ho h [hi [hp hn]] out hout; split.
  + exact: (shadow_oracle_inv T C lossN lossPP p q false o x ho h hi out hout).
  + split.
    * exact: (phase_oracle T lossN lossPP C p q false o x ho h hp out hout).
    * exact: (numeric_oracle T q C p false o x ho h hn out hout).
- move=> o x ho h [hi [hp hn]].
  exact: (cost_oracle T C q N lossN hN encN injN unifN encPP injPP unifPP
    lossPP p false o x h ho hi hp hn).
Qed.

Lemma shadow_bad_le (L : Locations) (sep : fseparate L (locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMTCR_rom T) c) :
  \P_[\dlet_(pp <- Pr_fst (th_dPP T))
    completed_run (code_link c (shadow_game T C p q false false))
      (set_heap empty_heap (tcr_pp_loc T) (Some pp))] (bad_pair (bad T))
    <= q%:R / N%:R.
Proof.
have hp : phase_inv T empty_heap by rewrite /phase_inv !get_empty_heap.
have he := defer_adaptive T C p q false lossN lossPP L sep c vc empty_heap hp.
rewrite /defer_seed get_empty_heap dlet_dmargin_ext in he.
rewrite he lift_heap_bad.
exact: deferred_bad_le.
Qed.

End Bound.
