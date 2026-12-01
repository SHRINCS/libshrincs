(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_state

    Revelation implies that the public seed has been initialized. This
    protocol invariant justifies the reduction's redundant GETPP call. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle tcrx completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.tcrx tcrx_rom.
#[local] Open Scope package_scope.

Section State.
Context (T : thf).

Definition seed_ready (h : heap) : Prop :=
  get_heap h tcrx_rev_loc -> isSome (get_heap h (tcrx_pp_loc T)).

Lemma seed_ready_empty : seed_ready empty_heap.
Proof. by rewrite /seed_ready !get_empty_heap. Qed.

Lemma seed_ready_put h (l : Location) (v : l) :
  l.1 != (tcrx_pp_loc T).1 -> l.1 != tcrx_rev_loc.1 ->
  seed_ready h -> seed_ready (set_heap h l v).
Proof.
move=> hp hr hi.
by rewrite /seed_ready !get_set_heap_neq //; rewrite eq_sym.
Qed.

Lemma seed_ready_some h pp : seed_ready (set_heap h (tcrx_pp_loc T) (Some pp)).
Proof. by rewrite /seed_ready get_set_heap_eq. Qed.

Lemma seed_ready_read x : completed_preserves seed_ready (read_hash T x).
Proof.
move=> h hi out.
rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y ho]]; first exact: hi.
  move: ho => /in_dunit -> /=.
  exact: seed_ready_put.
Qed.

Lemma seed_ready_charge q :
  completed_preserves seed_ready (rom_charge count_id q).
Proof.
move=> h hi out.
rewrite /rom_charge.
cbn [completed_run].
rewrite completed_assert.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
move=> /in_dunit -> /=.
exact: seed_ready_put.
Qed.

Lemma seed_ready_seed : completed_preserves seed_ready (get_pp T).
Proof.
move=> h hi out.
rewrite /get_pp /=.
case: (get_heap h (tcrx_pp_loc T)) => [pp|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[pp ho]]; first exact: hi.
  move: ho => /in_dunit -> /=.
  exact: seed_ready_some.
Qed.

Lemma seed_ready_reveal : completed_preserves seed_ready
    (pp ← get_pp T ;; #put tcrx_rev_loc := true ;; ret pp).
Proof.
move=> h hi out.
rewrite /get_pp.
cbn [bind completed_run].
case hp: (get_heap h (tcrx_pp_loc T)) => [pp|].
- move=> /in_dunit -> /=.
  by rewrite /seed_ready get_set_heap_eq get_set_heap_neq // hp.
- rewrite bind_assoc.
  move=> /completed_dist_support [->|[pp ho]]; first exact: hi.
  move: ho => /in_dunit -> /=.
  by rewrite /seed_ready get_set_heap_eq get_set_heap_neq // get_set_heap_eq.
Qed.

Lemma seed_ready_oracle C partner p q b o x :
  fhas (I_TCRX_rom T) o ->
  completed_preserves seed_ready (resolve (TCRX_rom T C partner p q b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /TCRX_rom /resolve /= coerce_kleisliE.
- case: x => t m.
  move=> h hi out.
  rewrite completed_assert.
  case: (C t); last by move=> /in_dunit ->.
  cbn [completed_run].
  rewrite completed_assert.
  case: (~~ get_heap h tcrx_rev_loc); last by move=> /in_dunit ->.
  cbn [completed_run].
  rewrite !completed_assert.
  case: (size (get_heap h (tcrx_tws_loc T)) < p)%nat;
    last by move=> /in_dunit ->.
  case: (t \notin get_heap h (tcrx_tws_loc T));
    last by move=> /in_dunit ->.
  case: (partner t \notin get_heap h (tcrx_tws_loc T));
    last by move=> /in_dunit ->.
  cbn [completed_run].
  apply: (completed_preserves_bind _ _ _ seed_ready_seed _).
  + move=> pp; exact: seed_ready_read.
  + do 2 apply: seed_ready_put => //.
- case: x.
  exact: seed_ready_reveal.
- case: x => j [t m].
  move=> h hi out.
  cbn [completed_run].
  rewrite completed_assert.
  case: (get_heap h tcrx_rev_loc); last by move=> /in_dunit ->.
  cbn [completed_run].
  case: (get_heap h (tcrx_pp_loc T)) => [pp|]; last first.
  { rewrite completed_bind_fail; by move=> /in_dunit ->. }
  rewrite /assertD /=.
  case: (getm (get_heap h (tcrx_tgts_loc T)) j) => [[t0 m0]|];
    last by move=> /in_dunit ->.
  case: (C t && ((t == t0) || (t == partner t0)) && (m != m0))%bool;
    last by move=> /in_dunit ->.
  apply: (completed_preserves_bind _ _ _ (seed_ready_charge q) _ h hi out).
  move=> u.
  apply: (completed_preserves_bind _ _ _ (seed_ready_read ((pp, t), m)) _).
  move=> y.
  apply: (completed_preserves_bind _ _ _ (seed_ready_read ((pp, t0), m0)) _).
  by move=> y0 s hs z /= /in_dunit ->.
- case: x => t m.
  move=> h hi out.
  rewrite completed_assert.
  case: (~~ C t); last by move=> /in_dunit ->.
  apply: (completed_preserves_bind _ _ _ seed_ready_seed _ h hi out).
  move=> pp; exact: seed_ready_read.
- apply: (completed_preserves_bind _ _ _ (seed_ready_charge q) _).
  move=> u; exact: seed_ready_read.
Qed.

End State.
