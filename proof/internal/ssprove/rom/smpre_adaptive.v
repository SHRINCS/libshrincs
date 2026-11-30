(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_adaptive

    Both CHECK worlds have the same good-event transcript as one common
    ideal execution. Thus the union of hidden and image hits is charged
    once, including executions in which the adversary aborts. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smpre smpre_cached smpre_shadow smpre_state
  smpre_invariant smpre_coupling completion completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smud_shadow smpre_rom smpre_cached smpre_shadow GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Adaptive.
Context (T : thf) (C : th_T T -> bool) (p q : nat).
Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T))
  (hPP : LosslessCode (th_dPP T)).
Context (L : Locations) (sepL : fseparate L (smpre_shadow.locations T)).

Lemma smpre_adversary_location (l l' : Location) :
  fhas L l -> fhas (smpre_shadow.locations T) l' -> l.1 != l'.1.
Proof.
move=> hl hl'.
have hn := notin_has_separate _ _ _ hl sepL.
apply/negP => /eqP he.
move/negP: hn; apply.
rewrite he.
exact: fhas_in hl'.
Qed.

Lemma smpre_adaptive_couple b {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMPRE_rom T) c) h :
  smpre_inv T C h ->
  ndist (bad_pair (bad T))
    (completed_run (code_link c (smpre_shadow_game T C p q true b)) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T))
      (completed_run (code_link c (smpre_shadow_game T C p q false false)) h)).
Proof.
move=> hi.
eapply completed_couple with (Inv := smpre_inv T C) (L := L)
  (I := I_SMPRE_rom T).
- exact: smpre_overlay_bad.
- move=> s l hl.
  apply: overlay_get.
  apply: smpre_adversary_location hl _; rewrite /smpre_shadow.locations; fmap_solve.
- move=> s l v hl.
  apply: overlay_put; apply: smpre_adversary_location hl _;
    rewrite /smpre_shadow.locations; fmap_solve.
- move=> s l v hl.
  apply: smpre_bad_put; apply: smpre_adversary_location hl _;
    rewrite /smpre_shadow.locations; fmap_solve.
- move=> s l v hl hs.
  apply: smpre_inv_put => //; apply: smpre_adversary_location hl _;
    rewrite /smpre_shadow.locations; fmap_solve.
- move=> o x ho s hs. exact: smpre_oracle_couple.
- move=> o x ho. exact: smpre_ideal_inv.
- move=> o x ho. exact: smpre_oracle_bad.
- move=> o x ho. exact: smpre_oracle_bad.
- exact: vc.
- exact: hi.
Qed.

Lemma smpre_adaptive_good b {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMPRE_rom T) c) h (E : pred (option A)) :
  smpre_inv T C h ->
  \P_[completed_run (code_link c (smpre_shadow_game T C p q true b)) (overlay T h)]
    [pred out | E out.1 && ~~ bad T out.2] =
  \P_[completed_run (code_link c (smpre_shadow_game T C p q false false)) h]
    [pred out | E out.1 && ~~ bad T out.2].
Proof.
move=> hi.
have hg (mu : {distr (option A * heap) / Axioms.R}) :
    \P_[ndist (bad_pair (bad T)) mu] [pred out | E out.1 && ~~ bad T out.2] =
    \P_[mu] [pred out | E out.1 && ~~ bad T out.2].
{ apply: pr_ndist => out /andP [_ hb]. exact: hb. }
rewrite -[LHS]hg -[RHS]hg (smpre_adaptive_couple b c vc h hi) pr_dmargin.
apply: eq_pr => -[a s].
by rewrite !inE /tw_pair /= smpre_overlay_bad.
Qed.

Lemma smpre_adaptive_bad b {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMPRE_rom T) c) h : smpre_inv T C h ->
  \P_[completed_run (code_link c (smpre_shadow_game T C p q true b)) (overlay T h)]
    (bad_pair (bad T)) =
  \P_[completed_run (code_link c (smpre_shadow_game T C p q false false)) h]
    (bad_pair (bad T)).
Proof.
move=> hi.
have hg := smpre_adaptive_good b c vc h predT hi.
change (\P_[completed_run (code_link c (smpre_shadow_game T C p q true b)) (overlay T h)]
  (predC (bad_pair (bad T))) =
  \P_[completed_run (code_link c (smpre_shadow_game T C p q false false)) h]
  (predC (bad_pair (bad T)))) in hg.
rewrite !pr_predC !completed_run_weight in hg.
exact: (subrI 1 hg).
Qed.

Lemma smpre_adaptive_bound {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMPRE_rom T) c) h (E : pred A) :
  smpre_inv T C h ->
  `|\P_[Pr_code (code_link c (smpre_shadow_game T C p q true true)) (overlay T h)]
      [pred out | E out.1] -
    \P_[Pr_code (code_link c (smpre_shadow_game T C p q true false)) (overlay T h)]
      [pred out | E out.1]| <=
  \P_[completed_run (code_link c (smpre_shadow_game T C p q false false)) h]
    (bad_pair (bad T)).
Proof.
move=> hi.
rewrite -(smpre_adaptive_bad false c vc h hi) -!completed_run_event.
eapply completed_good_bound with (bad0 := bad_pair (bad T));
  try exact: completed_run_weight.
- have ht := smpre_adaptive_good true c vc h predT hi.
  have hf := smpre_adaptive_good false c vc h predT hi.
  exact: eq_trans ht (esym hf).
- have ht := smpre_adaptive_good true c vc h
    (fun a => if a is Some x then E x else false) hi.
  have hf := smpre_adaptive_good false c vc h
    (fun a => if a is Some x then E x else false) hi.
  exact: eq_trans ht (esym hf).
Qed.

End Adaptive.
