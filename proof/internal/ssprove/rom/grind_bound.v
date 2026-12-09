(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_bound

    The completed shadow execution has bad-event probability at most q/N. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_phase smtcr_numeric
  smtcr_preservation smtcr_seed_kernel smtcr_deferred smtcr_cost smtcr_seed_cost
  smtcr_oracle_cost smud_bound completion completed_invariant completed_kernel
  grind grind_shadow grind_state grind_phase grind_numeric grind_preservation
  grind_deferred grind_oracle_cost
  completed_potential.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state
  grind_phase grind_numeric grind_preservation grind_deferred grind_oracle_cost
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Bound.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, m)).
Context (decode_outside : forall x, ~~ C x.1 -> decode x = None).
Context (prp : th_N T -> bool) (cap p q : nat).
Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (N : nat) (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).

Definition bound_inv h : Prop := state_inv T Mb C anchor enc decode h /\ phase_inv T h /\ numeric T q h.

Lemma bound_inv_empty : bound_inv empty_heap.
Proof.
split; first exact: state_inv_empty.
split.
- by rewrite /phase_inv !get_empty_heap.
- by rewrite /numeric !get_empty_heap; split.
Qed.

Lemma deferred_bad_le (L : Locations) (sep : fseparate L (locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) :
  (\dlet_(out <- completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false false)) empty_heap)
    dmargin (bad T) (defer_seed T out.2)) true <= q%:R / N%:R.
Proof.
have hf l (hl : fhas L l) l' (hl' : fhas (locations T Mb) l') : l.1 != l'.1.
{ have hn := notin_has_separate _ _ _ hl sep.
  apply/negP => /eqP he.
  move/negP: hn; apply.
  rewrite he; exact: fhas_in hl'. }
have he0 : cost T q N empty_heap = q%:R / N%:R by [].
rewrite -he0.
eapply (completed_potential_link (shadow_game T Mb decode C anchor enc prp cap p q false false)
  (stcrp_option_rom.I_STCRP_option_rom T Mb) L bound_inv (cost T q N)
  (fun h => dmargin (bad T) (defer_seed T h)) _ _ _ _ _ _ c vc empty_heap).
exact: bound_inv_empty.
Unshelve.
- exact: cost_nonnegative.
- move=> h [hi [hp hn]].
  exact: (deferred_bad_cost T q N hN encPP injPP unifPP h hp hn).
- move=> h l v hl [hi [hp hn]]; split.
  + apply: (state_inv_put T Mb C anchor enc decode h l v _ hi).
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
  + exact: (shadow_oracle_inv T Mb C anchor enc decode decode_enc decode_outside lossN lossPP prp cap p q false o x ho h hi out hout).
  + split.
    * exact: (phase_oracle T Mb C anchor enc decode lossN lossPP prp cap p q false o x ho h hp out hout).
    * exact: (numeric_oracle T Mb C anchor enc decode q prp cap p false o x ho h hn out hout).
- move=> o x ho h [hi [hp hn]].
  exact: (cost_oracle T Mb C anchor enc decode q N lossN hN encN injN unifN encPP injPP unifPP
    lossPP prp cap p false o x h ho hi hp hn).
Qed.

Lemma shadow_bad_le (L : Locations) (sep : fseparate L (locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) :
  \P_[\dlet_(pp <- Pr_fst (th_dPP T))
    completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false false))
      (set_heap empty_heap (tcr_pp_loc T) (Some pp))] (bad_pair (bad T))
    <= q%:R / N%:R.
Proof.
have hp : phase_inv T empty_heap by rewrite /phase_inv !get_empty_heap.
have he := defer_adaptive T Mb C anchor enc decode prp cap p q false lossN lossPP L sep c vc empty_heap hp.
rewrite /defer_seed get_empty_heap dlet_dmargin_ext in he.
rewrite he lift_heap_bad.
exact: deferred_bad_le.
Qed.

End Bound.
