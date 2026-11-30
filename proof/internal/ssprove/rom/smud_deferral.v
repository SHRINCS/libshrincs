(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_deferral

    Independent hidden-input resampling commutes with the ideal shadow
    game. It can therefore be postponed until the adaptive transcript,
    including any abort, has been fixed. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_resample completion completed_invariant
  completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Deferral.
Context (T : thf).
Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T)).

Definition ideal_tail (pp : th_PP T) (t : th_T T) : raw_code (th_N T) :=
  x ← th_dM T ;;
  y ← th_dN T ;;
  ps ← get (plants_loc T) ;;
  #put (plants_loc T) := (((pp, t), x), y) :: ps ;;
  ret y.

Lemma ideal_tail_run pp t h :
  completed_run (ideal_tail pp t) h =
  \dlet_(x <- Pr_fst (th_dM T)) \dlet_(y <- Pr_fst (th_dN T))
    dunit (Some y, set_heap h (plants_loc T)
      ((((pp, t), x), y) :: get_heap h (plants_loc T))).
Proof.
rewrite /ideal_tail completed_dist_bind //.
apply: eq_dlet => x.
by rewrite completed_dist_bind.
Qed.

Lemma redraw_tail_after pp t h :
  lift_heap (redraw_heap T) (completed_run (ideal_tail pp t) h) =
  \dlet_(y <- Pr_fst (th_dN T)) \dlet_(x <- Pr_fst (th_dM T))
    \dlet_(ps <- redraw T (get_heap h (plants_loc T)))
      dunit (Some y, set_heap h (plants_loc T) ((((pp, t), x), y) :: ps)).
Proof.
rewrite ideal_tail_run /lift_heap dlet_dlet_ext.
transitivity (\dlet_(_ <- Pr_fst (th_dM T))
  \dlet_(y <- Pr_fst (th_dN T)) \dlet_(x <- Pr_fst (th_dM T))
    \dlet_(ps <- redraw T (get_heap h (plants_loc T)))
      dunit (Some y, set_heap h (plants_loc T) ((((pp, t), x), y) :: ps))).
- apply: eq_dlet => x.
  rewrite dlet_dlet_ext.
  apply: eq_dlet => y.
  rewrite dlet_unit_ext /= redraw_cons dmargin_dlet_ext.
  apply: eq_dlet => x'.
  rewrite dmargin_dlet_ext.
  apply: eq_dlet => ps.
  by rewrite dmarginE dlet_unit_ext /replace_input /=.
- apply: distr_ext => z.
  by rewrite dletC pr_predT hM mul1r.
Qed.

Lemma redraw_tail pp t h :
  (\dlet_(s <- redraw_heap T h) completed_run (ideal_tail pp t) s) =
  lift_heap (redraw_heap T) (completed_run (ideal_tail pp t) h).
Proof.
rewrite redraw_tail_after /redraw_heap dlet_dmargin_ext.
transitivity (\dlet_(ps <- redraw T (get_heap h (plants_loc T)))
  \dlet_(x <- Pr_fst (th_dM T)) \dlet_(y <- Pr_fst (th_dN T))
    dunit (Some y, set_heap h (plants_loc T) ((((pp, t), x), y) :: ps))).
- apply: eq_dlet => ps.
  rewrite ideal_tail_run.
  apply: eq_dlet => x.
  apply: eq_dlet => y.
  by rewrite get_set_heap_eq set_heap_contract.
- rewrite dlet_commut.
  under eq_dlet do rewrite dlet_commut.
  by rewrite dlet_commut.
Qed.

Lemma redraw_query C p h t :
  (\dlet_(s <- redraw_heap T h) completed_run (query_body T C p false t) s) =
  lift_heap (redraw_heap T) (completed_run (query_body T C p false t) h).
Proof.
rewrite /query_body.
apply: completed_kernel_assert.
apply: completed_kernel_get; first by apply: redraw_get.
move=> revealed s.
apply: completed_kernel_assert.
apply: completed_kernel_get; first by apply: redraw_get.
move=> tws s'.
apply: completed_kernel_assert.
apply: completed_kernel_assert.
apply: completed_kernel_put; first by apply: redraw_put.
apply: completed_kernel_bind.
- eapply redraw_frame with (L := smud_rom.locations T).
  + move=> l hl.
    fmap_invert hl; by [].
  + exact: get_pp_valid.
- move=> pp s''.
  exact: redraw_tail.
Qed.

Lemma redraw_hash C q h x :
  (\dlet_(s <- redraw_heap T h) completed_run (hash_body T C q x) s) =
  lift_heap (redraw_heap T) (completed_run (hash_body T C q x) h).
Proof.
rewrite /hash_body.
apply: completed_kernel_bind.
- eapply redraw_frame with (L := smud_rom.locations T).
  + move=> l hl.
    fmap_invert hl; by [].
  + exact: charge_valid.
- move=> u s.
  apply: completed_kernel_get; first by apply: redraw_get.
  move=> qs s'.
  apply: completed_kernel_put; first by apply: redraw_put.
  eapply redraw_frame with (L := smud_rom.locations T).
  + move=> l hl.
    fmap_invert hl; by [].
  + exact: read_hash_valid.
Qed.

Lemma redraw_oracle C p q (o : opsig) (x : src o) h :
  fhas (I_SMUD_rom T) o ->
  (\dlet_(s <- redraw_heap T h)
    completed_run (resolve (shadow_game T C p q false) o x) s) =
  lift_heap (redraw_heap T)
    (completed_run (resolve (shadow_game T C p q false) o x) h).
Proof.
move=> ho.
have hf := redraw_original T C p q false o x h ho.
fmap_invert ho.
- rewrite shadow_query_resolve.
  exact: redraw_query.
- rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- case: x => t m in hf *.
  rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: redraw_hash.
Qed.

Lemma redraw_adaptive C p q (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c) h :
  (\dlet_(s <- redraw_heap T h)
    completed_run (code_link c (shadow_game T C p q false)) s) =
  lift_heap (redraw_heap T)
    (completed_run (code_link c (shadow_game T C p q false)) h).
Proof.
have hloc l : fhas L l -> l.1 != (plants_loc T).1.
{ move=> hl.
  have hn := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  by move: hn; rewrite he /smud_shadow.locations domm_mkfmap !inE eqxx ?orbT ?orTb. }
eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
  (I := I_SMUD_rom T) (K := redraw_heap T).
- move=> s l hl.
  apply: redraw_get.
  exact: hloc.
- move=> s l v hl.
  apply: redraw_put.
  exact: hloc.
- by [].
- move=> o x ho s _.
  exact: redraw_oracle.
- by move=> o x ho s _ out hout.
- exact: vc.
- by [].
Qed.

End Deferral.
