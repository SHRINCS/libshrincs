(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_search

    Bounded search preserves heap invariants, transports exact couplings,
    and certifies every returned witness. Completion retains exhausted
    searches and aborted subcomputations without conditioning. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind completion completed_invariant heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation grind_scan.
#[local] Open Scope package_scope.

Section Search.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool).
Context (read : th_T T * th_M T -> raw_code (th_N T)).
Context (P : heap -> Prop) (t : th_T T) (m : Mb).
Context (hp : forall i, C (enc t m i).1 -> completed_preserves P (read (enc t m i))).

Lemma search_preserves cs :
  completed_preserves P (search T C Mb enc prp read t m cs).
Proof.
elim: cs => [|i cs ih].
- by move=> h hh out /= /in_dunit ->.
- cbn [search].
  case hc: (C (enc t m i).1); last exact: ih.
  apply: completed_preserves_bind (hp i hc) _ => y.
  case: (prp y); last exact: ih.
  by move=> h hh out /= /in_dunit ->.
Qed.

Context (R : heap -> (th_T T * th_M T) -> th_N T -> Prop).
Context (hw : forall i h y s, C (enc t m i).1 -> P h ->
  (Some y, s) \in dinsupp (completed_run (read (enc t m i)) h) ->
  R s (enc t m i) y).

Lemma search_answer cs h y i s : P h ->
  (Some (Some (y, i)), s) \in dinsupp
    (completed_run (search T C Mb enc prp read t m cs) h) ->
  i \in cs /\ C (enc t m i).1 /\ prp y /\ R s (enc t m i) y.
Proof.
move: h y i s.
elim: cs => [|j cs ih] h y i s hi.
- cbn [search completed_run].
  by move=> /in_dunit.
- cbn [search].
  case hc: (C (enc t m j).1); last first.
  { move=> ho; have [hm hs] := ih h y i s hi ho.
    split; last exact: hs.
    by rewrite in_cons hm orbT. }
  rewrite completed_run_bind.
  move=> /dinsupp_dlet [[[z|] h'] hz ho]; last first.
  { by move: ho; rewrite -in_dinsupp => /in_dunit. }
  move: ho; rewrite -in_dinsupp.
  case hzpr: (prp z).
  + move=> /in_dunit [-> -> ->].
    split; first by rewrite in_cons eqxx.
    split; first exact: hc.
    split; first exact: hzpr.
    exact: (hw j h z h' hc hi hz).
  + move=> ho.
    have hh := hp j hc h hi (Some z, h') hz.
    have [hm hs] := ih h' y i s hh ho.
    split; last exact: hs.
    by rewrite in_cons hm orbT.
Qed.

End Search.

Section Transport.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool).
Context (read0 read1 : th_T T * th_M T -> raw_code (th_N T)).
Context (P : heap -> Prop) (F : heap -> heap) (t : th_T T) (m : Mb).
Context (hp : forall i, C (enc t m i).1 -> completed_preserves P (read1 (enc t m i))).
Context (he : forall i h, C (enc t m i).1 -> P h ->
  completed_run (read0 (enc t m i)) (F h) =
  dmargin (tw_pair F) (completed_run (read1 (enc t m i)) h)).

Lemma search_transport cs h : P h ->
  completed_run (search T C Mb enc prp read0 t m cs) (F h) =
  dmargin (tw_pair F) (completed_run (search T C Mb enc prp read1 t m cs) h).
Proof.
move: h.
elim: cs => [|i cs ih] h hi.
- by rewrite /= dmarginE dlet_unit_ext.
- cbn [search].
  case hc: (C (enc t m i).1); last exact: ih.
  rewrite !completed_run_bind (he i h hc hi) dlet_dmargin_ext dmargin_dlet_ext.
  apply: distr_ext => z.
  apply: eq_in_dlet => // -[[y|] s] hs z' /=; last by
    rewrite dmarginE dlet_unit_ext.
  case: (prp y); first by rewrite /= dmarginE dlet_unit_ext.
  rewrite (ih s (hp i hc h hi (Some y, s) hs)).
  by [].
Qed.

End Transport.
