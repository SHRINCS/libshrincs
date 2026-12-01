(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_frozen_values

    Cached full digests agree with their assigned tape slots. Frozen reads
    preserve that agreement and return the assigned full digest. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_state itsr_slots itsr_slot_kernel
  itsr_frozen itsr_reads itsr_registers completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_state
  itsr_slot_kernel itsr_frozen itsr_reads itsr_registers.
#[local] Open Scope package_scope.

Module itsr_frozen_values.
Section FrozenValues.
Context (F : khf).

Definition cache_consistent (origins : chMap (hash_input F) slot)
    (tape : chMap slot (kh_N F)) (table : chMap (hash_input F) (kh_N F)) :=
  forall x y, getm table x = Some y ->
    exists s, getm origins x = Some s /\ getm tape s = Some y.
Definition heap_cache h := cache_consistent (get_heap h (origins_loc F))
  (get_heap h (tape_loc F)) (get_heap h (map_loc F)).

Lemma cache_store origins tape table x s y : cache_consistent origins tape table ->
  getm origins x = Some s -> getm tape s = Some y ->
  cache_consistent origins tape (setm table x y).
Proof.
move=> hc hx hy z v; rewrite setmE; case hzx : (z == x).
- move=> [<-]; exists s; by rewrite (eqP hzx).
- exact: hc.
Qed.

Lemma cache_register origins tape table x s : cache_consistent origins tape table ->
  getm origins x = None -> cache_consistent (setm origins x s) tape table.
Proof.
move=> hc hx z y hy; have [t [hz ht]] := hc z y hy.
exists t; split; last exact ht.
rewrite setmE; case hzx : (z == x); last exact hz.
by rewrite (eqP hzx) hx in hz.
Qed.

Lemma frozen_cache p q h : frozen_state F p q h -> heap_cache h.
Proof.
move=> [h0 [hi hh]].
move: hh; rewrite /complete_heap dmarginE => /dinsupp_dlet [t ht hh].
move: hh; rewrite -in_dinsupp => /in_dunit ->.
rewrite /heap_cache get_set_heap_eq !get_set_heap_neq //.
move=> x y hy.
have ha := hi.1.2.1 x.
rewrite hy in ha.
case ho : (getm (get_heap h0 (origins_loc F)) x) => [s|] in ha; last by [].
exists s; split; first exact ho.
exact: (itsr_complete_preserves slot (kh_N F) (kh_dN F) (all_slots p q)
  _ s y t (esym ha) ht).
Qed.

Lemma frozen_read_run s x h : completed_run (read_value F true s x) h =
  if getm (get_heap h (map_loc F)) x is Some y then dunit (Some y, h) else
  if getm (get_heap h (tape_loc F)) s is Some y then
    dunit (Some y, set_heap (set_heap h (tape_loc F) (get_heap h (tape_loc F)))
      (map_loc F) (setm (get_heap h (map_loc F)) x y))
  else dunit (None, h).
Proof.
case hm : (getm (get_heap h (map_loc F)) x) => [y|].
- exact: read_value_present hm.
- case ht : (getm (get_heap h (tape_loc F)) s) => [y|].
  + exact: frozen_read_missing hm ht.
  + rewrite /read_value; cbn [completed_run]; rewrite hm /=.
    cbn [bind completed_run]; rewrite ht /=.
    change (completed_run (bind (@fail (kh_N F)) (fun y =>
      #put (tape_loc F) := setm (get_heap h (tape_loc F)) s y ;;
      #put (map_loc F) := setm (get_heap h (map_loc F)) x y ;; ret y)) h =
      dunit (None, h)).
    exact: completed_bind_fail.
Qed.

Lemma frozen_read_tape s x t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t) (read_value F true s x).
Proof.
move=> h he out; rewrite frozen_read_run.
case: (getm (get_heap h (map_loc F)) x) => [y|]; first by move=> /in_dunit ->.
case: (getm (get_heap h (tape_loc F)) s) => [y|]; last by move=> /in_dunit ->.
move=> /in_dunit -> /=.
by rewrite get_set_heap_neq // get_set_heap_eq.
Qed.

Lemma frozen_read_cache s x h : heap_cache h ->
  getm (get_heap h (origins_loc F)) x = Some s ->
  forall out, out \in dinsupp (completed_run (read_value F true s x) h) ->
    heap_cache out.2.
Proof.
move=> hc hx out; rewrite frozen_read_run.
case: (getm (get_heap h (map_loc F)) x) => [y|]; first by move=> /in_dunit ->.
case ht : (getm (get_heap h (tape_loc F)) s) => [y|]; last by move=> /in_dunit ->.
move=> /in_dunit -> /=.
rewrite /heap_cache
  (get_set_heap_neq _ (map_loc F) _ (origins_loc F) erefl)
  (get_set_heap_neq _ (tape_loc F) _ (origins_loc F) erefl)
  (get_set_heap_neq _ (map_loc F) _ (tape_loc F) erefl) !get_set_heap_eq.
exact: cache_store hc hx ht.
Qed.

Lemma frozen_read_answer s x h y h' : heap_cache h ->
  getm (get_heap h (origins_loc F)) x = Some s ->
  (Some y, h') \in dinsupp (completed_run (read_value F true s x) h) ->
  getm (get_heap h (tape_loc F)) s = Some y.
Proof.
move=> hc hx; rewrite frozen_read_run.
case hm : (getm (get_heap h (map_loc F)) x) => [z|].
- move=> /in_dunit [-> _].
  have [t [ho ht]] := hc x z hm.
  rewrite hx in ho; by case: ho => ->.
- case ht : (getm (get_heap h (tape_loc F)) s) => [z|].
  + by move=> /in_dunit [-> _].
  + by move=> /in_dunit [].
Qed.

End FrozenValues.
End itsr_frozen_values.
