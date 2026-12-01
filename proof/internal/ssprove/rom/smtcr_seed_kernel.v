(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_seed_kernel

    Resample the hidden seed until revelation; keep it fixed afterward. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_semantics completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Seed.
Context (T : thf).

Definition defer_seed (h : heap) : {distr heap / Axioms.R} :=
  if get_heap h tcr_rev_loc then dunit h else
    dmargin (fun pp => set_heap h (tcr_pp_loc T) (Some pp)) (Pr_fst (th_dPP T)).

Lemma defer_get h (l : Location) : l.1 != (tcr_pp_loc T).1 ->
  forall s, s \in dinsupp (defer_seed h) -> get_heap s l = get_heap h l.
Proof.
move=> hl s; rewrite /defer_seed.
case: (get_heap h tcr_rev_loc); first by move=> /in_dunit ->.
rewrite dmarginE.
move=> /dinsupp_dlet [pp hp hs].
move: hs; rewrite -in_dinsupp => /in_dunit ->.
by rewrite get_set_heap_neq.
Qed.

Lemma defer_put h (l : Location) (v : l) :
  l.1 != (tcr_pp_loc T).1 -> l.1 != tcr_rev_loc.1 ->
  defer_seed (set_heap h l v) = dmargin (fun s => set_heap s l v) (defer_seed h).
Proof.
move=> hp hr.
have hr' : tcr_rev_loc.1 != l.1 by rewrite eq_sym.
rewrite /defer_seed get_set_heap_neq //.
case: (get_heap h tcr_rev_loc); first by rewrite dmarginE dlet_unit_ext.
rewrite [RHS]dmarginE dlet_dmargin_ext [LHS]dmarginE.
apply: eq_dlet => pp.
by rewrite set_heap_commut.
Qed.

Lemma defer_frame (L : Locations)
    (hloc : forall l : Location, fhas L l ->
      l.1 != (tcr_pp_loc T).1 /\ l.1 != tcr_rev_loc.1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  (\dlet_(s <- defer_seed h) completed_run c s) =
  lift_heap defer_seed (completed_run c h).
Proof.
eapply completed_kernel_frame with (L := L).
- move=> s l hl; apply: defer_get; exact: (hloc l hl).1.
- move=> s l v hl; apply: defer_put; exact: (hloc l hl).1 || exact: (hloc l hl).2.
- exact: vc.
Qed.

Lemma defer_after {A : choiceType} (c : raw_code A) h :
  get_heap h tcr_rev_loc = true ->
  (forall out, out \in dinsupp (completed_run c h) -> get_heap out.2 tcr_rev_loc = true) ->
  (\dlet_(s <- defer_seed h) completed_run c s) =
  lift_heap defer_seed (completed_run c h).
Proof.
move=> hr hout.
rewrite /defer_seed hr dlet_unit_ext /lift_heap.
transitivity (\dlet_(out <- completed_run c h) dunit out).
- apply: distr_ext => z; by rewrite dlet_dunit_id.
- apply: distr_ext => z.
  apply: eq_in_dlet => // -[a s] hs z'.
  by rewrite (hout (a, s) hs) dmarginE dlet_unit_ext.
Qed.

Lemma defer_read x h :
  (\dlet_(s <- defer_seed h) completed_run (read_hash T x) s) =
  lift_heap defer_seed (completed_run (read_hash T x) h).
Proof.
eapply defer_frame with (L := [fmap map_loc T]).
- move=> l hl; fmap_invert hl; by [].
- rewrite /read_hash /rom_read; ssprove_valid.
Qed.

Lemma defer_row x h :
  (\dlet_(s <- defer_seed h) completed_run (read_row T false x) s) =
  lift_heap defer_seed (completed_run (read_row T false x) h).
Proof.
eapply defer_frame with (L := [fmap row_loc T]).
- move=> l hl; fmap_invert hl; by [].
- rewrite /read_row; ssprove_valid.
Qed.

Lemma defer_charge q h :
  (\dlet_(s <- defer_seed h) completed_run (rom_charge 4101 q) s) =
  lift_heap defer_seed (completed_run (rom_charge 4101 q) h).
Proof.
eapply defer_frame with (L := [fmap count_loc]).
- move=> l hl; fmap_invert hl; by [].
- rewrite /rom_charge /count_loc; ssprove_valid.
Qed.

Lemma completed_frame_get (L : Locations) (l : Location) (v : l)
    (hloc : forall l' : Location, fhas L l' -> l.1 != l'.1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) :
  completed_preserves (fun h => get_heap h l = v) c.
Proof.
have he : code_link c emptym = c := code_link_scheme L A c emptym vc.
rewrite -he.
apply: completed_preserves_link vc _ _.
- move=> l' v' hl' h hv; by rewrite get_set_heap_neq //; apply: hloc.
- move=> o ho x; exfalso; exact: fhas_empty ho.
Qed.

Lemma defer_after_valid (L : Locations)
    (hloc : forall l : Location, fhas L l -> tcr_rev_loc.1 != l.1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  get_heap h tcr_rev_loc = true ->
  (\dlet_(s <- defer_seed h) completed_run c s) =
  lift_heap defer_seed (completed_run c h).
Proof.
move=> hr; apply: (defer_after c h hr).
exact: (completed_frame_get L tcr_rev_loc true hloc c vc h hr).
Qed.

Lemma defer_branch {A : choiceType} (c1 c0 : raw_code A) h :
  (forall s, get_heap s tcr_rev_loc = true ->
    (\dlet_(s' <- defer_seed s) completed_run c1 s') =
      lift_heap defer_seed (completed_run c1 s)) ->
  (forall s, get_heap s tcr_rev_loc = false ->
    (\dlet_(s' <- defer_seed s) completed_run c0 s') =
      lift_heap defer_seed (completed_run c0 s)) ->
  (\dlet_(s <- defer_seed h) completed_run
    (r ← get tcr_rev_loc ;; if r then c1 else c0) s) =
  lift_heap defer_seed (completed_run
    (r ← get tcr_rev_loc ;; if r then c1 else c0) h).
Proof.
move=> hc1 hc0.
cbn [completed_run].
transitivity (\dlet_(s <- defer_seed h)
  completed_run (if get_heap h tcr_rev_loc then c1 else c0) s).
- apply: distr_ext => z.
  apply: eq_in_dlet => // s hs z'.
  by rewrite (defer_get h tcr_rev_loc erefl s hs).
- case hr: (get_heap h tcr_rev_loc); [exact: hc1 | exact: hc0].
Qed.

End Seed.
