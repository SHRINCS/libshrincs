(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.bound

    The deferred game pays at most q/N for the union of a pre-reveal
    seed hit and a post-reveal collision. Both challenge bits have the
    same good law and the same bad mass, which enters the bound once. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import lossless.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_phase smtcr_numeric
  smtcr_preservation smtcr_seed_kernel smtcr_deferred smtcr_cost smtcr_seed_cost
  smtcr_oracle_cost smud_bound completion completed_invariant completed_kernel
  grind grind_shadow
  completed_potential.
From Shrincs.internal.ssprove.rom Require Import smtcr_adaptive smtcr_bound smud_warm.
From Shrincs.internal.ssprove.suf.grind Require Import
  shadow state sticky preservation deferral cost adaptive.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
Import strong_shadow.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Bound.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, enc t m i)).
Context (decode_outside : forall x, ~~ C x.1 -> decode x = None).
Context (prp : th_N T -> bool) (cap p q : nat).
Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (N : nat) (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).

Definition bound_inv h : Prop :=
  state_inv T Mb C anchor enc decode prp h /\ phase_inv T h /\ numeric T q h.

Lemma bound_inv_empty : bound_inv empty_heap.
Proof.
split; first exact: state_inv_empty.
split.
- by rewrite /phase_inv !get_empty_heap.
- by rewrite /numeric !get_empty_heap; split.
Qed.

Lemma deferred_bad_le (L : Locations) (sep : fseparate L (locations T Mb))
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) :
  (\dlet_(out <- completed_run
      (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false false)) empty_heap)
    dmargin (bad T) (defer_seed T out.2)) true <= q%:R / N%:R.
Proof.
have hf l (hl : fhas L l) l' (hl' : fhas (locations T Mb) l') : l.1 != l'.1.
{ have hn := notin_has_separate _ _ _ hl sep.
  apply/negP => /eqP he.
  move/negP: hn; apply.
  rewrite he; exact: fhas_in hl'. }
have he0 : cost T q N empty_heap = q%:R / N%:R by [].
rewrite -he0.
eapply (completed_potential_link
  (shadow_game T Mb decode C anchor enc prp cap p q false false)
  (stcrp_option_rom.I_STCRP_option_rom T Mb) L bound_inv (cost T q N)
  (fun h => dmargin (bad T) (defer_seed T h)) _ _ _ _ _ _ c vc empty_heap).
exact: bound_inv_empty.
Unshelve.
- exact: cost_nonnegative.
- move=> h [hi [hp hn]].
  exact: (deferred_bad_cost T q N hN encPP injPP unifPP h hp hn).
- move=> h l v hl [hi [hp hn]]; split.
  + apply: (state_inv_put T Mb C anchor enc decode prp h l v _ hi).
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
  + exact: (shadow_oracle_inv T Mb C anchor enc decode prp
      decode_enc decode_outside lossN lossPP cap p q false o x ho h hi out hout).
  + split.
    * exact: (phase_oracle T Mb C anchor enc decode lossN lossPP
        prp cap p q false o x ho h hp out hout).
    * exact: (numeric_oracle T Mb C anchor enc decode q prp cap p false o x ho h hn out hout).
- move=> o x ho h [hi [hp hn]].
  exact: (cost_oracle T Mb C anchor enc decode prp q N lossN hN
    encN injN unifN encPP injPP unifPP
    lossPP cap p false o x h ho hi hp hn).
Qed.

Lemma shadow_bad_le (L : Locations) (sep : fseparate L (locations T Mb))
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) :
  \P_[\dlet_(pp <- Pr_fst (th_dPP T))
    completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false false))
      (set_heap empty_heap (tcr_pp_loc T) (Some pp))] (bad_pair (bad T))
    <= q%:R / N%:R.
Proof.
have hp : phase_inv T empty_heap by rewrite /phase_inv !get_empty_heap.
have he := defer_adaptive T Mb C anchor enc decode prp cap p q false
  lossN lossPP L sep c vc empty_heap hp.
rewrite /defer_seed get_empty_heap dlet_dmargin_ext in he.
rewrite he lift_heap_bad.
exact: deferred_bad_le.
Qed.

End Bound.

Section ShadowBound.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, enc t m i)).
Context (decode_outside : forall x, ~~ C x.1 -> decode x = None).
Context (prp : th_N T -> bool) (cap p q : nat).
Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (L : Locations) (sep : fseparate L (locations T Mb)).
Context {A : choiceType} (c : raw_code A)
  (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c).

Definition real_mu b := \dlet_(pp <- Pr_fst (th_dPP T))
  completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true b))
    (overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))).

Definition ideal_mu := \dlet_(pp <- Pr_fst (th_dPP T))
  completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false false))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp)).

Lemma initial_inv pp :
  state_inv T Mb C anchor enc decode prp
    (set_heap empty_heap (tcr_pp_loc T) (Some pp)).
Proof.
apply: state_inv_pre_seed; first exact: state_inv_empty.
by rewrite get_empty_heap.
Qed.

Lemma real_weight b : dweight (real_mu b) = 1.
Proof.
apply: dweight_dlet_one; last by move=> pp; apply: completed_run_weight.
by rewrite pr_predT.
Qed.

Lemma ideal_weight : dweight ideal_mu = 1.
Proof.
apply: dweight_dlet_one; last by move=> pp; apply: completed_run_weight.
by rewrite pr_predT.
Qed.

Lemma real_good b (E : pred (option A)) :
  \P_[real_mu b] [pred out | E out.1 && ~~ bad T out.2] =
  \P_[ideal_mu] [pred out | E out.1 && ~~ bad T out.2].
Proof.
rewrite /real_mu /ideal_mu !pr_dlet.
apply: eq_exp => pp _.
apply: (shadow_adaptive_good T Mb C anchor enc decode prp
  decode_enc decode_outside
  cap p q lossN lossPP b pp L sep c vc _ E (initial_inv pp)).
exact: get_set_heap_eq.
Qed.

Lemma real_bad b : \P_[real_mu b] (bad_pair (bad T)) =
  \P_[ideal_mu] (bad_pair (bad T)).
Proof.
have hg := real_good b predT.
change (\P_[real_mu b] (predC (bad_pair (bad T))) =
  \P_[ideal_mu] (predC (bad_pair (bad T)))) in hg.
rewrite !pr_predC real_weight ideal_weight in hg.
exact: subrI hg.
Qed.

Lemma real_bits_bound (E : pred (option A)) :
  `|\P_[real_mu true] [pred out | E out.1] -
    \P_[real_mu false] [pred out | E out.1]| <=
  \P_[ideal_mu] (bad_pair (bad T)).
Proof.
rewrite -(real_bad false).
apply: completed_good_bound; try exact: real_weight.
- have ht := real_good true predT.
  have hf := real_good false predT.
  exact: eq_trans ht (esym hf).
- exact: eq_trans (real_good true E) (esym (real_good false E)).
Qed.

Lemma real_output b a :
  \P_[real_mu b] [pred out | out.1 == Some a] =
  (\dlet_(pp <- Pr_fst (th_dPP T))
    dfst (Pr_code (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true b))
      (overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) a.
Proof.
rewrite /real_mu pr_dlet [RHS]pr_pred1 [RHS]pr_dlet.
apply: eq_exp => pp _.
rewrite -pr_pred1 -completed_fst_some pr_pred1 pr_dmargin.
by [].
Qed.

Lemma shadow_code_bound (N : nat) (hN : (0 < N)%nat)
    (encN : 'I_N -> th_N T) (injN : injective encN)
    (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2)
    (encPP : 'I_N -> th_PP T) (injPP : injective encPP)
    (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2) a :
  `|(\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c
        (shadow_game T Mb decode C anchor enc prp cap p q true true))
        (overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) a -
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c
        (shadow_game T Mb decode C anchor enc prp cap p q true false))
        (overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) a|
    <= q%:R / N%:R.
Proof.
rewrite -!real_output.
apply: le_trans (real_bits_bound (fun out => out == Some a)) _.
exact: (shadow_bad_le T Mb C anchor enc decode decode_enc decode_outside
  prp cap p q lossN lossPP N hN encN injN unifN
  encPP injPP unifPP L sep c vc).
Qed.

End ShadowBound.
