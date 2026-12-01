(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_image

    Transport support invariants through a commuting heap kernel. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.rom Require Import
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Definition kernel_image (K : heap_kernel) (P : heap -> Prop) h :=
  exists h0, P h0 /\ h \in dinsupp (K h0).

Lemma kernel_source (K : heap_kernel) (A : choiceType) (c0 c1 : raw_code A) h0 h out :
  (\dlet_(s <- K h0) completed_run c0 s) = lift_heap K (completed_run c1 h0) ->
  h \in dinsupp (K h0) -> out \in dinsupp (completed_run c0 h) ->
  exists out0, out0 \in dinsupp (completed_run c1 h0) /\
    out.1 = out0.1 /\ out.2 \in dinsupp (K out0.2).
Proof.
move=> hk hh hout.
have hs : out \in dinsupp (\dlet_(s <- K h0) completed_run c0 s).
{ apply: dlet_dinsupp hh _; by rewrite -in_dinsupp. }
rewrite hk /lift_heap in hs.
move/dinsupp_dlet: hs => [out0 ho hs].
move: hs; rewrite -in_dinsupp dmarginE => /dinsupp_dlet [s hs hpair].
move: hpair; rewrite -in_dinsupp => /in_dunit -> /=.
by exists out0; split; [exact ho | split].
Qed.

Lemma kernel_image_preserves (K : heap_kernel) (P : heap -> Prop)
    (A : choiceType) (c0 c1 : raw_code A) :
  (forall h, P h -> (\dlet_(s <- K h) completed_run c0 s) =
    lift_heap K (completed_run c1 h)) ->
  completed_preserves P c1 -> completed_preserves (kernel_image K P) c0.
Proof.
move=> hk hp h [h0 [hi hh]] out hout.
have [out0 [ho [he hs]]] := kernel_source K A c0 c1 h0 h out (hk h0 hi) hh hout.
exists out0.2; split; last exact hs.
exact: (hp h0 hi out0 ho).
Qed.

Lemma kernel_image_put (K : heap_kernel) (P : heap -> Prop) h (l : Location) (v : l) :
  (forall h0, K (set_heap h0 l v) = dmargin (fun s => set_heap s l v) (K h0)) ->
  (forall h0, P h0 -> P (set_heap h0 l v)) ->
  kernel_image K P h -> kernel_image K P (set_heap h l v).
Proof.
move=> hk hp [h0 [hi hh]].
exists (set_heap h0 l v); split; first exact: hp.
rewrite hk dmarginE.
apply: dlet_dinsupp hh _.
by rewrite dunit1E eqxx oner_eq0.
Qed.
