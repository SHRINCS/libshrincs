(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_classification

    Fresh challenge origins are logged; direct origins are logged exactly
    when they have been pulled. Every pull names an assigned direct origin. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_query_update.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_query_update.
#[local] Open Scope package_scope.

Module itsr_classification.
Section Classification.
Context (F : khf).

Definition classified (origins : chMap (hash_input F) slot)
    (pulls : chMap 'nat 'nat) (log : seq (hash_input F)) :=
  (forall x, (x \in log) = if getm origins x is Some s then
    (s.1 || isSome (getm pulls s.2))%bool else false) /\
  (forall i j, getm pulls i = Some j ->
    exists x, getm origins x = Some (direct_slot i)).

Lemma classified_empty : classified emptym emptym [::].
Proof.
split; [by move=> x; rewrite emptymE | by move=> i j; rewrite emptymE].
Qed.

Lemma classified_fresh_direct origins pulls log x i :
  classified origins pulls log -> getm origins x = None -> getm pulls i = None ->
  classified (setm origins x (direct_slot i)) pulls log.
Proof.
move=> [hc hp] hx hi; split.
- move=> z; rewrite setmE; case hzx : (z == x); last exact: hc.
  by rewrite (eqP hzx) (hc x) hx /direct_slot /= hi.
- move=> a j ha; have [z hz] := hp a j ha.
  exists z; rewrite setmE.
  have hzx : z != x.
  { apply/eqP=> he; by rewrite he hx in hz. }
  by rewrite (negbTE hzx).
Qed.

Lemma classified_fresh_challenge origins pulls log x j :
  classified origins pulls log -> getm origins x = None ->
  classified (setm origins x (challenge_slot j)) pulls (rcons log x).
Proof.
move=> [hc hp] hx; split.
- move=> z; rewrite mem_rcons setmE inE.
  case hzx : (z == x); first by [].
  by rewrite /= hc.
- move=> a t ha; have [z hz] := hp a t ha.
  exists z; rewrite setmE.
  have hzx : z != x.
  { apply/eqP=> he; by rewrite he hx in hz. }
  by rewrite (negbTE hzx).
Qed.

Lemma classified_repeat origins pulls log x :
  classified origins pulls log -> x \in log ->
  classified origins pulls (rcons log x).
Proof.
move=> [hc hp] hx; split; last exact hp.
move=> z; rewrite mem_rcons inE hc.
case hz : (z == x); last by [].
by rewrite (eqP hz) -hc hx.
Qed.

Lemma classified_pull origins pulls log x i j :
  origin_unique F origins -> classified origins pulls log ->
  getm origins x = Some (direct_slot i) -> getm pulls i = None ->
  classified origins (setm pulls i j) (rcons log x).
Proof.
move=> hu [hc hp] hx hi; split.
- move=> z; rewrite mem_rcons inE hc.
  case hz : (getm origins z) => [[b a]|].
  + case: b hz => hz /=; first by rewrite orbT.
    rewrite setmE; case hai : (a == i).
    * have hzx : z = x.
      { apply: (hu z x (direct_slot i)); last exact hx.
        by rewrite hz /direct_slot (eqP hai). }
      by rewrite hzx eqxx.
    * have hzx : z != x.
      { apply/eqP=> he; rewrite he hx in hz.
        case: hz => he'; by rewrite he' eqxx in hai. }
      by rewrite (negbTE hzx).
  + have hzx : z != x.
    { apply/eqP=> he; by rewrite he hx in hz. }
    by rewrite (negbTE hzx).
- move=> a t; rewrite setmE; case hai : (a == i).
  + move=> _; exists x; by rewrite (eqP hai).
  + exact: hp.
Qed.

Lemma classified_existing_query origins pulls log x s j :
  origin_unique F origins -> classified origins pulls log -> getm origins x = Some s ->
  classified origins (pull_update j s pulls) (rcons log x).
Proof.
move=> hu hc hx; case: s hx => [b i] hx.
case: b hx => hx.
- rewrite /pull_update /=; apply: (classified_repeat origins pulls log x hc).
  by rewrite hc.1 hx.
- rewrite /pull_update /=; case hi : (getm pulls i) => [t|].
  + apply: (classified_repeat origins pulls log x hc).
    by rewrite hc.1 hx /= hi.
  + exact: (classified_pull origins pulls log x i j hu hc hx hi).
Qed.

Lemma classified_direct_unassigned origins pulls log i :
  classified origins pulls log ->
  (forall x, getm origins x != Some (direct_slot i)) -> getm pulls i = None.
Proof.
move=> [_ hp] hn; case hi : (getm pulls i) => [j|] //.
have [x hx] := hp i j hi.
by move: (hn x); rewrite hx eqxx.
Qed.

Definition heap_classified h := classified (get_heap h (origins_loc F))
  (get_heap h pulls_loc) (get_heap h (itsr_log_loc F)).

Lemma heap_classified_empty : heap_classified empty_heap.
Proof. rewrite /heap_classified !get_empty_heap; exact: classified_empty. Qed.

Lemma heap_classified_transfer h h' :
  get_heap h' (origins_loc F) = get_heap h (origins_loc F) ->
  get_heap h' pulls_loc = get_heap h pulls_loc ->
  get_heap h' (itsr_log_loc F) = get_heap h (itsr_log_loc F) ->
  heap_classified h -> heap_classified h'.
Proof. by move=> ho hp hl; rewrite /heap_classified ho hp hl. Qed.

Lemma heap_classified_put h (l : Location) (v : l) :
  (origins_loc F).1 != l.1 -> pulls_loc.1 != l.1 -> (itsr_log_loc F).1 != l.1 ->
  heap_classified h -> heap_classified (set_heap h l v).
Proof.
move=> ho hp hl.
apply: (heap_classified_transfer h (set_heap h l v)).
- exact: get_set_heap_neq.
- exact: get_set_heap_neq.
- exact: get_set_heap_neq.
Qed.

End Classification.
End itsr_classification.
