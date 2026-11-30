(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_seeded

    A sampled public seed remains initialized. This invariant permits
    ghost erasure of both shadow worlds from a common seeded state. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_invariant smud_erasure
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow.
#[local] Open Scope package_scope.

Section Seeded.
Context (T : thf).

Definition seeded (h : heap) : Prop := is_true (isSome (get_heap h (ud_pp_loc T))).

Lemma seeded_put h (l : Location) (v : l) :
  l.1 != (ud_pp_loc T).1 -> seeded h -> seeded (set_heap h l v).
Proof. move=> hl; by rewrite /seeded get_set_heap_neq // eq_sym. Qed.

Lemma seeded_get_pp : completed_preserves seeded (get_pp T).
Proof.
apply: completed_get_pp_frame => h pp hs.
by rewrite /seeded get_set_heap_eq.
Qed.

Lemma seeded_read x : completed_preserves seeded (read_hash T x).
Proof.
move=> h hs out.
rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y hy]]; first exact: hs.
  move: hy => /in_dunit -> /=.
  apply: seeded_put => //.
Qed.

Lemma seeded_query C p b t : completed_preserves seeded (query_body T C p b t).
Proof.
move=> h hs out.
rewrite /query_body !completed_assert.
case: (C t); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case: (~~ get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite !completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat; last by move=> /in_dunit ->.
case: (t \notin get_heap h (ud_tws_loc T)); last by move=> /in_dunit ->.
cbn [completed_run].
set s := set_heap h (ud_tws_loc T) (rcons (get_heap h (ud_tws_loc T)) t).
have hs' : seeded s by apply: seeded_put => //.
apply: (completed_preserves_bind _ _ _ seeded_get_pp _ s hs' out).
move=> pp.
apply: completed_preserves_bind (completed_dist_preserves _ _) _.
move=> x.
apply: completed_preserves_bind.
- case: b; first exact: seeded_read.
  exact: completed_dist_preserves.
- move=> y h' hp out' /= /in_dunit -> /=.
  apply: seeded_put => //.
Qed.

Lemma seeded_reveal :
  completed_preserves seeded (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind seeded_get_pp _.
move=> pp h hs out /= /in_dunit -> /=.
apply: seeded_put => //.
Qed.

Lemma seeded_eval C t m :
  completed_preserves seeded
    (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)).
Proof.
move=> h hs out.
rewrite completed_assert.
case: (~~ C t); last by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ seeded_get_pp _ h hs out).
move=> pp.
exact: seeded_read.
Qed.

Lemma seeded_hash C q x : completed_preserves seeded (hash_body T C q x).
Proof.
move=> h hs out.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
apply: seeded_read.
by rewrite /seeded !get_set_heap_neq.
Qed.

Lemma seeded_oracle C p q b (o : opsig) (x : src o) :
  fhas (I_SMUD_rom T) o ->
  completed_preserves seeded (resolve (shadow_game T C p q b) o x).
Proof.
move=> ho.
fmap_invert ho.
- rewrite shadow_query_resolve.
  exact: seeded_query.
- case: x.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: seeded_reveal.
- case: x => t m.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: seeded_eval.
- rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: seeded_hash.
Qed.

Context (hM : LosslessCode (th_dM T)).

Lemma erase_seeded_oracle C p q b (o : opsig) (x : src o) h :
  fhas (I_SMUD_rom T) o -> seeded h ->
  completed_run (resolve (SMUD_rom T C p q b) o x) (erase T h) =
  dmargin (tw_pair (erase T))
    (completed_run (resolve (shadow_game T C p q b) o x) h).
Proof.
move=> ho hs.
case: b; first exact: erase_real_oracle.
have hf := erase_original T C p q false o x h ho.
fmap_invert ho.
- rewrite shadow_query_resolve.
  move: hs; rewrite /seeded.
  case hp: (get_heap h (ud_pp_loc T)) => [pp|] // _.
  exact: (erase_ideal_query T hM C p q h x pp hp).
- rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- case: x => t m in hf *.
  rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_hash.
Qed.

Lemma erase_seeded_adaptive C p q b (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c) h :
  seeded h ->
  completed_run (code_link c (SMUD_rom T C p q b)) (erase T h) =
  dmargin (tw_pair (erase T))
    (completed_run (code_link c (shadow_game T C p q b)) h).
Proof.
move=> hs.
have hn l : fhas L l -> forall l' : Location,
    fhas (smud_shadow.locations T) l' -> l.1 != l'.1.
{ move=> hl l' hl'.
  have hnot := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  move/negP: hnot; apply.
  rewrite he.
  exact: fhas_in hl'. }
have hk : (\dlet_(s <- dunit (erase T h))
      completed_run (code_link c (SMUD_rom T C p q b)) s) =
    lift_heap (fun s => dunit (erase T s))
      (completed_run (code_link c (shadow_game T C p q b)) h).
{ eapply completed_kernel_link with (Inv := seeded) (L := L)
    (I := I_SMUD_rom T) (K := fun s => dunit (erase T s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    apply: erase_get; apply: (hn l hl); rewrite /smud_shadow.locations; fmap_solve.
  - move=> s l v hl.
    rewrite dmarginE dlet_unit_ext.
    congr (dunit _).
    apply: erase_put; apply: (hn l hl); rewrite /smud_shadow.locations; fmap_solve.
  - move=> s l v hl hp.
    apply: seeded_put => //.
    apply: (hn l hl); rewrite /smud_shadow.locations; fmap_solve.
  - move=> o x ho s hp.
    rewrite dlet_unit_ext (erase_seeded_oracle C p q b o x s ho hp).
    rewrite /lift_heap dmarginE.
    apply: eq_dlet => -[a s'].
    by rewrite dmarginE dlet_unit_ext.
  - move=> o x ho.
    exact: seeded_oracle.
  - exact: vc.
  - exact: hs. }
rewrite dlet_unit_ext in hk.
rewrite hk /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma erase_seeded_event C p q b (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c)
    h (E : pred A) : seeded h ->
  \P_[Pr_code (code_link c (SMUD_rom T C p q b)) (erase T h)]
    [pred out | E out.1] =
  \P_[Pr_code (code_link c (shadow_game T C p q b)) h]
    [pred out | E out.1].
Proof.
move=> hs.
rewrite -[LHS]completed_run_event -[RHS]completed_run_event.
rewrite (erase_seeded_adaptive C p q b L sepL c vc h hs) pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

End Seeded.
