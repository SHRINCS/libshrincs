(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_adaptive

    The oracle coupling lifts to an arbitrary adaptive adversary. Completed
    executions retain abort mass, so the resulting advantage bound requires
    no losslessness assumption on adversarial code. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_state prf_coupling
  prf_invariant completion completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Adaptive.
Context (F : khf) (key : kh_K F) (p q : nat).
Context (hN : LosslessCode (kh_dN F)).
Context (L : Locations) (sepL : fseparate L (prf_shadow.locations F)).

Lemma prf_adversary_locations (l : Location) : fhas L l ->
  [/\ l.1 != (map_loc F).1, l.1 != (plants_loc F).1,
      l.1 != (queries_loc F).1, l.1 != (prf_qs_loc F).1 &
      l.1 != (prf_k_loc F).1].
Proof.
move=> hl.
have hn := notin_has_separate _ _ _ hl sepL.
split; apply/negP => /eqP he;
  move: hn; rewrite he /prf_shadow.locations domm_mkfmap !inE eqxx
    ?orbT ?orTb //.
Qed.

Lemma prf_adaptive_couple {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_PRF_rom F) c) h :
  prf_inv F key h ->
  ndist (bad_pair (prf_bad F key))
    (completed_run (code_link c (prf_shadow_game F p q true)) (prf_overlay F key h)) =
  dmargin (tw_pair (prf_overlay F key))
    (ndist (bad_pair (prf_bad F key))
      (completed_run (code_link c (prf_shadow_game F p q false)) h)).
Proof.
move=> hi.
eapply completed_couple with (Inv := prf_inv F key) (L := L)
  (I := I_PRF_rom F).
- exact: prf_overlay_bad.
- move=> s l hl.
  have [hm hp hq ht hk] := prf_adversary_locations l hl.
  exact: prf_overlay_get.
- move=> s l v hl.
  have [hm hp hq ht hk] := prf_adversary_locations l hl.
  exact: prf_overlay_put.
- move=> s l v hl.
  have [hm hp hq ht hk] := prf_adversary_locations l hl.
  exact: prf_bad_put.
- move=> s l v hl hs.
  have [hm hp hq ht hk] := prf_adversary_locations l hl.
  exact: prf_inv_put.
- move=> o x ho s hs.
  apply: prf_oracle_couple => //.
- move=> o x ho.
  exact: prf_ideal_inv.
- move=> o x ho.
  exact: prf_oracle_bad.
- move=> o x ho.
  exact: prf_oracle_bad.
- exact: vc.
- exact: hi.
Qed.

Lemma prf_adaptive_good {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_PRF_rom F) c) h (E : pred (option A)) :
  prf_inv F key h ->
  \P_[completed_run (code_link c (prf_shadow_game F p q true)) (prf_overlay F key h)]
    [pred out | E out.1 && ~~ prf_bad F key out.2] =
  \P_[completed_run (code_link c (prf_shadow_game F p q false)) h]
    [pred out | E out.1 && ~~ prf_bad F key out.2].
Proof.
move=> hi.
have hg (mu : {distr (option A * heap) / Axioms.R}) :
    \P_[ndist (bad_pair (prf_bad F key)) mu] [pred out | E out.1 && ~~ prf_bad F key out.2] =
    \P_[mu] [pred out | E out.1 && ~~ prf_bad F key out.2].
{ apply: pr_ndist => out /andP [_ hb].
  exact: hb. }
rewrite -[LHS]hg -[RHS]hg (prf_adaptive_couple c vc h hi) pr_dmargin.
apply: eq_pr => -[a s].
by rewrite !inE /tw_pair /= prf_overlay_bad.
Qed.

Lemma prf_adaptive_bound {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_PRF_rom F) c) h (E : pred A) :
  prf_inv F key h ->
  `|\P_[Pr_code (code_link c (prf_shadow_game F p q true)) (prf_overlay F key h)]
      [pred out | E out.1] -
    \P_[Pr_code (code_link c (prf_shadow_game F p q false)) h]
      [pred out | E out.1]| <=
  \P_[completed_run (code_link c (prf_shadow_game F p q false)) h]
    (bad_pair (prf_bad F key)).
Proof.
move=> hi.
rewrite -!completed_run_event.
eapply completed_good_bound with (bad0 := bad_pair (prf_bad F key));
  try exact: completed_run_weight.
- have := prf_adaptive_good c vc h predT hi.
  by [].
- exact: (prf_adaptive_good c vc h
    (fun a => if a is Some x then E x else false) hi).
Qed.

End Adaptive.
