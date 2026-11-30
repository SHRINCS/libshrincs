(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_shadow_adaptive

    The oracle coupling lifts to an arbitrary adaptive adversary. Completed
    executions retain abort mass, so the resulting advantage bound requires
    no losslessness assumption on adversarial code. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_coupling
  smud_shadow_invariant completion completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Adaptive.
Context (T : thf) (C : th_T T -> bool) (p q : nat).
Context (hN : LosslessCode (th_dN T)) (hM : LosslessCode (th_dM T)).
Context (hPP : LosslessCode (th_dPP T)).
Context (L : Locations) (sepL : fseparate L (smud_shadow.locations T)).

Lemma shadow_adversary_locations (l : Location) : fhas L l ->
  [/\ l.1 != (map_loc T).1, l.1 != (plants_loc T).1,
      l.1 != (queries_loc T).1 & l.1 != (ud_tws_loc T).1].
Proof.
move=> hl.
have hn := notin_has_separate _ _ _ hl sepL.
split; apply/negP => /eqP he;
  move: hn; rewrite he /smud_shadow.locations domm_mkfmap !inE eqxx
    ?orbT ?orTb //.
Qed.

Lemma shadow_adaptive_couple {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMUD_rom T) c) h :
  shadow_inv T C h ->
  ndist (bad_pair (bad T))
    (completed_run (code_link c (shadow_game T C p q true)) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run (code_link c (shadow_game T C p q false)) h)).
Proof.
move=> hi.
eapply completed_couple with (Inv := shadow_inv T C) (L := L)
  (I := I_SMUD_rom T).
- exact: overlay_bad.
- move=> s l hl.
  have [hm hp hq ht] := shadow_adversary_locations l hl.
  exact: overlay_get.
- move=> s l v hl.
  have [hm hp hq ht] := shadow_adversary_locations l hl.
  exact: overlay_put.
- move=> s l v hl.
  have [hm hp hq ht] := shadow_adversary_locations l hl.
  exact: bad_put.
- move=> s l v hl hs.
  have [hm hp hq ht] := shadow_adversary_locations l hl.
  exact: shadow_inv_put.
- move=> o x ho s hs.
  apply: shadow_oracle_couple => //.
- move=> o x ho.
  exact: shadow_ideal_inv.
- move=> o x ho.
  exact: shadow_oracle_bad.
- move=> o x ho.
  exact: shadow_oracle_bad.
- exact: vc.
- exact: hi.
Qed.

Lemma shadow_adaptive_good {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMUD_rom T) c) h (E : pred (option A)) :
  shadow_inv T C h ->
  \P_[completed_run (code_link c (shadow_game T C p q true)) (overlay T h)]
    [pred out | E out.1 && ~~ bad T out.2] =
  \P_[completed_run (code_link c (shadow_game T C p q false)) h]
    [pred out | E out.1 && ~~ bad T out.2].
Proof.
move=> hi.
have hg (mu : {distr (option A * heap) / Axioms.R}) :
    \P_[ndist (bad_pair (bad T)) mu] [pred out | E out.1 && ~~ bad T out.2] =
    \P_[mu] [pred out | E out.1 && ~~ bad T out.2].
{ apply: pr_ndist => out /andP [_ hb].
  exact: hb. }
rewrite -[LHS]hg -[RHS]hg (shadow_adaptive_couple c vc h hi) pr_dmargin.
apply: eq_pr => -[a s].
by rewrite !inE /tw_pair /= overlay_bad.
Qed.

Lemma shadow_adaptive_bound {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMUD_rom T) c) h (E : pred A) :
  shadow_inv T C h ->
  `|\P_[Pr_code (code_link c (shadow_game T C p q true)) (overlay T h)]
      [pred out | E out.1] -
    \P_[Pr_code (code_link c (shadow_game T C p q false)) h]
      [pred out | E out.1]| <=
  \P_[completed_run (code_link c (shadow_game T C p q false)) h]
    (bad_pair (bad T)).
Proof.
move=> hi.
rewrite -!completed_run_event.
eapply completed_good_bound with (bad0 := bad_pair (bad T));
  try exact: completed_run_weight.
- have := shadow_adaptive_good c vc h predT hi.
  by [].
- exact: (shadow_adaptive_good c vc h
    (fun a => if a is Some x then E x else false) hi).
Qed.

End Adaptive.
