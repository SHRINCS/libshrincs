(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_redraw

    The ideal transcript is independent of the hidden key. Its key can
    be resampled after the full execution, including an adversarial abort. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_state prf_invariant prf_adaptive completion
  completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow.
#[local] Open Scope package_scope.

Section Redraw.
Context (F : khf).

Definition prf_redraw (h : heap) : {distr heap / Axioms.R} :=
  dmargin (fun k => set_heap h (prf_k_loc F) (Some k)) (Pr_fst (kh_dK F)).

Lemma prf_redraw_get h (l : Location) : l.1 != (prf_k_loc F).1 ->
  forall s, s \in dinsupp (prf_redraw h) -> get_heap s l = get_heap h l.
Proof.
move=> hl s.
rewrite /prf_redraw dmarginE => /dinsupp_dlet [k hk hs].
move: hs; rewrite -in_dinsupp => /in_dunit ->.
by rewrite get_set_heap_neq.
Qed.

Lemma prf_redraw_put h (l : Location) (v : l) : l.1 != (prf_k_loc F).1 ->
  prf_redraw (set_heap h l v) = dmargin (fun s => set_heap s l v) (prf_redraw h).
Proof.
move=> hl.
rewrite /prf_redraw [RHS]dmarginE dlet_dmargin_ext [LHS]dmarginE.
apply: eq_dlet => k.
congr (dunit _).
exact: set_heap_commut.
Qed.

Lemma prf_redraw_frame (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 != (prf_k_loc F).1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  (\dlet_(s <- prf_redraw h) completed_run c s) =
  lift_heap prf_redraw (completed_run c h).
Proof.
eapply completed_kernel_frame with (L := L) (K := prf_redraw) (h := h).
- move=> s l hl. apply: prf_redraw_get. exact: hloc.
- move=> s l v hl. apply: prf_redraw_put. exact: hloc.
- exact: vc.
Qed.

Definition prf_silent_query p m : raw_code (kh_N F) :=
  ms ← get (prf_qs_loc F) ;;
  #assert (size ms < p)%nat ;;
  #assert (m \notin ms) ;;
  #put (prf_qs_loc F) := rcons ms m ;;
  y ← kh_dN F ;;
  ps ← get (plants_loc F) ;;
  #put (plants_loc F) := (m, y) :: ps ;;
  ret y.

Lemma prf_query_seeded p m h k : get_heap h (prf_k_loc F) = Some k ->
  completed_run (query_body F p false m) h = completed_run (prf_silent_query p m) h.
Proof.
move=> hk.
rewrite /query_body /prf_silent_query /get_key.
cbn [bind completed_run].
rewrite !completed_assert.
case: (_ < p)%nat => //.
case: (m \notin _) => //.
cbn [bind completed_run].
by rewrite get_set_heap_neq // hk.
Qed.

Lemma prf_redraw_query p m h k : get_heap h (prf_k_loc F) = Some k ->
  (\dlet_(s <- prf_redraw h) completed_run (query_body F p false m) s) =
  lift_heap prf_redraw (completed_run (query_body F p false m) h).
Proof.
move=> hk.
rewrite (prf_query_seeded p m h k hk).
transitivity (\dlet_(s <- prf_redraw h) completed_run (prf_silent_query p m) s).
- rewrite /prf_redraw !dlet_dmargin_ext.
  apply: eq_dlet => k'.
  apply: prf_query_seeded.
  exact: get_set_heap_eq.
- eapply prf_redraw_frame with (L := [fmap prf_qs_loc F; plants_loc F]).
  + move=> l hl. fmap_invert hl; by [].
  + rewrite /prf_silent_query. ssprove_valid.
Qed.

Lemma prf_redraw_hash q x h :
  (\dlet_(s <- prf_redraw h) completed_run (hash_body F q x) s) =
  lift_heap prf_redraw (completed_run (hash_body F q x) h).
Proof.
eapply prf_redraw_frame with (L := [fmap count_loc; queries_loc F; map_loc F]).
- move=> l hl. fmap_invert hl; by [].
- rewrite /hash_body /rom_charge /read_hash /rom_read /map_loc /count_loc.
  ssprove_valid.
Qed.

Lemma prf_redraw_adaptive key p q (L : Locations)
    (sepL : fseparate L (locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) h :
  prf_inv F key h ->
  (\dlet_(s <- prf_redraw h) completed_run (code_link c (prf_shadow_game F p q false)) s) =
  lift_heap prf_redraw (completed_run (code_link c (prf_shadow_game F p q false)) h).
Proof.
move=> hi.
eapply completed_kernel_link with (Inv := prf_inv F key) (L := L)
  (I := I_PRF_rom F) (K := prf_redraw).
- move=> s l hl.
  have [_ _ _ _ hk] := prf_adversary_locations F L sepL l hl.
  exact: prf_redraw_get.
- move=> s l v hl.
  have [_ _ _ _ hk] := prf_adversary_locations F L sepL l hl.
  exact: prf_redraw_put.
- move=> s l v hl hs.
  have [hm hp hq ht hk] := prf_adversary_locations F L sepL l hl.
  exact: prf_inv_put.
- move=> o x ho s [hk _].
  fmap_invert ho.
  + rewrite shadow_query_resolve. exact: prf_redraw_query hk.
  + rewrite shadow_hash_resolve. exact: prf_redraw_hash.
- move=> o x ho. exact: prf_ideal_inv.
- exact: vc.
- exact: hi.
Qed.

End Redraw.
