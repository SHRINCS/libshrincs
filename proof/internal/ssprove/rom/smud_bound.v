(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_bound

    The adaptive shadow SM-UD bound. Hidden inputs can be resampled after
    the completed ideal transcript, where distinct tweaks and the shared
    HASH budget give q/N without a challenge-budget factor. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_adaptive
  smud_numeric smud_resample smud_deferral smud_invariant
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow GRing.Theory Num.Theory
  Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Lemma lift_heap_bad (K : heap_kernel) {A : choiceType}
    (mu : {distr (A * heap) / Axioms.R}) (B : heap -> bool) :
  \P_[lift_heap K mu] (bad_pair B) =
  (\dlet_(out <- mu) dmargin B (K out.2)) true.
Proof.
rewrite /lift_heap pr_dlet pr_pred1 pr_dlet.
apply: eq_exp => out _.
rewrite !pr_dmargin.
apply: eq_pr => s.
change (B s = (B s == true)).
by case: (B s).
Qed.

Section Bound.
Context (T : thf).

Definition shadow_initial (pp : th_PP T) : heap :=
  set_heap
    (set_heap (set_heap empty_heap (ud_pp_loc T) (Some pp)) (plants_loc T) [::])
    (map_loc T) emptym.

Lemma initial_plants pp : get_heap (shadow_initial pp) (plants_loc T) = [::].
Proof. by rewrite /shadow_initial get_set_heap_neq // get_set_heap_eq. Qed.

Lemma initial_map pp : get_heap (shadow_initial pp) (map_loc T) = emptym.
Proof. by rewrite /shadow_initial get_set_heap_eq. Qed.

Lemma initial_seed pp : get_heap (shadow_initial pp) (ud_pp_loc T) = Some pp.
Proof.
by rewrite /shadow_initial get_set_heap_neq // get_set_heap_neq // get_set_heap_eq.
Qed.

Lemma initial_queries pp : get_heap (shadow_initial pp) (queries_loc T) = [::].
Proof. by rewrite /shadow_initial !get_set_heap_neq. Qed.

Lemma initial_count pp : get_heap (shadow_initial pp) count_loc = 0%nat.
Proof. by rewrite /shadow_initial !get_set_heap_neq. Qed.

Lemma initial_numeric C q pp : numeric_inv T C q (shadow_initial pp).
Proof.
rewrite /numeric_inv /shadow_inv /numeric initial_plants initial_map
  initial_queries initial_count.
split.
- split.
  + by move=> pl; rewrite in_nil.
  + by move=> x y; rewrite emptymE.
- by split.
Qed.

Lemma initial_redraw pp : redraw_heap T (shadow_initial pp) = dunit (shadow_initial pp).
Proof.
rewrite /redraw_heap initial_plants /= dmarginE dlet_unit_ext.
congr (dunit _).
rewrite /shadow_initial.
rewrite (set_heap_commut _ (map_loc T) _ (plants_loc T) _) //.
by rewrite set_heap_contract.
Qed.

Lemma initial_overlay pp : overlay T (shadow_initial pp) = shadow_initial pp.
Proof.
rewrite /overlay initial_plants initial_map plant_table_nil.
by rewrite /shadow_initial set_heap_contract.
Qed.

Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T)).
Context (N : nat) (hpos : (0 < N)%nat)
  (enc : 'I_N -> th_M T) (henc : injective enc)
  (huniform : Pr_fst (th_dM T) = dmargin enc (uniform N).π2).

Lemma shadow_bad_le C p q (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c) pp :
  \P_[completed_run (code_link c (shadow_game T C p q false)) (shadow_initial pp)]
    (bad_pair (bad T)) <= q%:R / N%:R.
Proof.
have hd := redraw_adaptive T hM hN C p q L sepL c vc (shadow_initial pp).
rewrite initial_redraw dlet_unit_ext in hd.
rewrite {1}hd lift_heap_bad.
apply: dlet_support_le; first by rewrite divr_ge0 ?ler0n.
move=> out hout.
have [hi [hu hcnt hq]] := numeric_adaptive T C q L p sepL c vc
  (shadow_initial pp) (initial_numeric C q pp) out hout.
have he : dmargin (bad T) (redraw_heap T out.2) true =
    \P_[redraw_heap T out.2] (bad T).
{ rewrite pr_pred1 pr_dmargin.
  apply: eq_pr => s.
  change ((bad T s == true) = bad T s).
  by case: (bad T s). }
rewrite he redraw_bad.
apply: le_trans (redraw_bad_le T N hpos enc henc huniform _ _ hu) _.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
exact: leq_trans hcnt hq.
Qed.

Lemma shadow_code_bound (hPP : LosslessCode (th_dPP T)) C p q (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c)
    pp (E : pred A) :
  `|\P_[Pr_code (code_link c (shadow_game T C p q true)) (shadow_initial pp)]
      [pred out | E out.1] -
    \P_[Pr_code (code_link c (shadow_game T C p q false)) (shadow_initial pp)]
      [pred out | E out.1]| <= q%:R / N%:R.
Proof.
have [hi _] := initial_numeric C q pp.
have hb := shadow_adaptive_bound T C p q hN hM hPP L sepL c vc
  (shadow_initial pp) E hi.
rewrite initial_overlay in hb.
exact: le_trans hb (shadow_bad_le C p q L sepL c vc pp).
Qed.

End Bound.
