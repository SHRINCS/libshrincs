(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_shadow_bound

    Both real bits have the same good-event law and hence the same bad
    mass. Their distinguishing advantage pays for that mass only once. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import lossless.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_adaptive smtcr_bound
  grind grind_shadow grind_state grind_adaptive grind_bound
  completion smud_warm.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state grind_adaptive grind_bound
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section ShadowBound.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, m)).
Context (decode_outside : forall x, ~~ C x.1 -> decode x = None).
Context (prp : th_N T -> bool) (cap p q : nat).
Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (L : Locations) (sep : fseparate L (locations T Mb)).
Context {A : choiceType} (c : raw_code A) (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c).

Definition real_mu b := \dlet_(pp <- Pr_fst (th_dPP T))
  completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true b))
    (overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))).
Definition ideal_mu := \dlet_(pp <- Pr_fst (th_dPP T))
  completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false false))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp)).

Lemma initial_inv pp : state_inv T Mb C anchor enc decode (set_heap empty_heap (tcr_pp_loc T) (Some pp)).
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
apply: (shadow_adaptive_good T Mb C anchor enc decode decode_enc decode_outside prp cap p q lossN lossPP b pp L sep c vc _ E
  (initial_inv pp)).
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
      dfst (Pr_code (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true true))
        (overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) a -
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true false))
        (overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) a|
    <= q%:R / N%:R.
Proof.
rewrite -!real_output.
apply: le_trans (real_bits_bound (fun out => out == Some a)) _.
exact: (shadow_bad_le T Mb C anchor enc decode decode_enc decode_outside prp cap p q lossN lossPP N hN encN injN unifN encPP injPP unifPP
  L sep c vc).
Qed.

End ShadowBound.
