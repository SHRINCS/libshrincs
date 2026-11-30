(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_adaptive

    Both real bits agree with the same shadow execution outside bad.
    Completed semantics includes adversarial aborts. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_preservation smtcr_coupling
  completion completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Adaptive.
Context (T : thf) (C : th_T T -> bool) (p q : nat).
Context (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T)).

Lemma shadow_adaptive_couple b pp (L : Locations)
    (sep : fseparate L (locations T)) {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMTCR_rom T) c) h :
  state_inv T C h -> get_heap h (tcr_pp_loc T) = Some pp ->
  ndist (bad_pair (bad T))
    (completed_run (code_link c (shadow_game T C p q true b)) (overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T))
    (completed_run (code_link c (shadow_game T C p q false false)) h)).
Proof.
move=> hi hp.
have hf l (hl : fhas L l) l' (hl' : fhas (locations T) l') : l.1 != l'.1.
{ have hn := notin_has_separate _ _ _ hl sep.
  apply/negP => /eqP he.
  move/negP: hn; apply.
  rewrite he.
  exact: fhas_in hl'. }
eapply completed_couple with
  (Inv := fun s => state_inv T C s /\ get_heap s (tcr_pp_loc T) = Some pp)
  (L := L) (I := I_SMTCR_rom T).
- exact: overlay_bad.
- move=> s l hl; apply: overlay_get.
  + apply: (hf l hl (map_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl (row_loc T)); by rewrite /locations; fmap_solve.
- move=> s l v hl; apply: overlay_put.
  + apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl (map_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl (row_loc T)); by rewrite /locations; fmap_solve.
- move=> s l v hl; apply: bad_put.
  + apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl (seeds_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl hit_loc); by rewrite /locations; fmap_solve.
- move=> s l v hl [hs hpp]; split.
  + apply: (state_inv_put T C s l v _ hs).
    move=> l' hl'; rewrite eq_sym; exact: (hf l hl l' hl').
  + rewrite get_set_heap_neq // eq_sym.
    apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
- move=> o x ho s [hs hpp].
  exact: (shadow_oracle_couple T hN C p q b pp o x ho s hs hpp).
- move=> o x ho s [hs hpp] out hout; split.
  + exact: (shadow_oracle_inv T C hN hPP p q false o x ho s hs out hout).
  + exact: (shadow_oracle_seed T C p q false false o x pp ho s hpp out hout).
- move=> o x ho; exact: shadow_oracle_bad.
- move=> o x ho; exact: shadow_oracle_bad.
- exact: vc.
- by split.
Qed.

Lemma shadow_adaptive_good b pp (L : Locations)
    (sep : fseparate L (locations T)) {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMTCR_rom T) c) h (E : pred (option A)) :
  state_inv T C h -> get_heap h (tcr_pp_loc T) = Some pp ->
  \P_[completed_run (code_link c (shadow_game T C p q true b)) (overlay T h)]
    [pred out | E out.1 && ~~ bad T out.2] =
  \P_[completed_run (code_link c (shadow_game T C p q false false)) h]
    [pred out | E out.1 && ~~ bad T out.2].
Proof.
move=> hi hp.
have hg (mu : {distr (option A * heap) / Axioms.R}) :
    \P_[ndist (bad_pair (bad T)) mu] [pred out | E out.1 && ~~ bad T out.2] =
    \P_[mu] [pred out | E out.1 && ~~ bad T out.2].
{ apply: pr_ndist => out /andP [_ hb].
  exact: hb. }
rewrite -[LHS]hg -[RHS]hg (shadow_adaptive_couple b pp L sep c vc h hi hp)
  pr_dmargin.
apply: eq_pr => -[a s].
by rewrite !inE /tw_pair /= overlay_bad.
Qed.

End Adaptive.
