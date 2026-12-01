(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_frozen_answers

    Charged answers are full tape values. Evaluation of the registered
    challenge log returns exactly the union of its assigned parsed values. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_reads itsr_registers itsr_charged itsr_entries
  itsr_read_classification itsr_frozen_values completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_reads itsr_registers
  itsr_charged itsr_entries itsr_read_classification itsr_frozen_values.
#[local] Open Scope package_scope.

Module itsr_frozen_answers.
Section FrozenHashValues.
Context (F : khf).

Lemma heap_cache_put h (l : Location) (v : l) :
  (origins_loc F).1 != l.1 -> (tape_loc F).1 != l.1 -> (map_loc F).1 != l.1 ->
  heap_cache F h -> heap_cache F (set_heap h l v).
Proof.
move=> ho ht hm hc; rewrite /heap_cache
  (get_set_heap_neq h l v (origins_loc F) ho)
  (get_set_heap_neq h l v (tape_loc F) ht)
  (get_set_heap_neq h l v (map_loc F) hm); exact hc.
Qed.

Lemma register_cache s x : completed_preserves (heap_cache F) (register F s x).
Proof.
move=> h hc out; rewrite register_run.
case hx : (getm (get_heap h (origins_loc F)) x) => [old|]; first by move=> /in_dunit ->.
move=> /in_dunit -> /=.
rewrite /heap_cache get_set_heap_eq !get_set_heap_neq //.
exact: cache_register hc hx.
Qed.

Lemma register_origin s x h old h' :
  (Some old, h') \in dinsupp (completed_run (register F s x) h) ->
  getm (get_heap h' (origins_loc F)) x = Some old.
Proof.
rewrite register_run; case hx : (getm (get_heap h (origins_loc F)) x) => [t|].
- by move=> /in_dunit [-> ->].
- move=> /in_dunit [-> ->]; by rewrite get_set_heap_eq setmE eqxx.
Qed.

Lemma frozen_hash_cache s x :
  completed_preserves (heap_cache F) (itsr_trace.read_hash F true s x).
Proof.
move=> h hc out; rewrite /itsr_trace.read_hash completed_run_bind.
move=> /dinsupp_dlet [[[old|] h1] hr hout].
- have hc1 := register_cache s x h hc (Some old, h1) hr.
  have hx1 := register_origin s x h old h1 hr.
  apply: (frozen_read_cache F old x h1 hc1 hx1 out).
  by rewrite in_dinsupp.
- have hc1 := register_cache s x h hc (None, h1) hr.
  move: hout; rewrite -in_dinsupp => /in_dunit ->; exact hc1.
Qed.

Lemma frozen_hash_tape s x t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t)
    (itsr_trace.read_hash F true s x).
Proof.
rewrite /itsr_trace.read_hash.
apply: completed_preserves_bind _ (fun old => frozen_read_tape F old x t).
move=> h he out hout.
by rewrite (register_get F s x h (tape_loc F) out erefl hout).
Qed.

Lemma frozen_hash_answer s x h y h' : heap_cache F h ->
  (Some y, h') \in dinsupp (completed_run (itsr_trace.read_hash F true s x) h) ->
  exists old, getm (get_heap h' (origins_loc F)) x = Some old /\
    getm (get_heap h (tape_loc F)) old = Some y.
Proof.
move=> hc; rewrite /itsr_trace.read_hash completed_run_bind.
move=> /dinsupp_dlet [[[old|] h1] hr hout].
- have hc1 := register_cache s x h hc (Some old, h1) hr.
  have hx1 := register_origin s x h old h1 hr.
  have hs : (Some y, h') \in dinsupp (completed_run (read_value F true old x) h1)
    by rewrite in_dinsupp.
  exists old; split.
  + by rewrite (read_value_get F true old x h1 (origins_loc F)
      (Some y, h') erefl erefl hs).
  + have hy := frozen_read_answer F old x h1 y h' hc1 hx1 hs.
    by move: hy; rewrite (register_get F s x h (tape_loc F) (Some old, h1) erefl hr).
- by move: hout; rewrite -in_dinsupp => /in_dunit [].
Qed.

Lemma frozen_charged_cache q x : completed_preserves (heap_cache F) (charged_read F true q x).
Proof.
move=> h hc out; rewrite charged_read_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
apply: frozen_hash_cache; exact: heap_cache_put hc.
Qed.

Lemma frozen_charged_tape q x t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t) (charged_read F true q x).
Proof.
move=> h he out; rewrite charged_read_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
apply: frozen_hash_tape.
by rewrite get_set_heap_neq.
Qed.

Lemma frozen_charged_answer q x h y h' : heap_cache F h ->
  (Some y, h') \in dinsupp (completed_run (charged_read F true q x) h) ->
  exists old, getm (get_heap h' (origins_loc F)) x = Some old /\
    getm (get_heap h (tape_loc F)) old = Some y.
Proof.
move=> hc; rewrite charged_read_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit [].
move=> hs.
have hc1 : heap_cache F (set_heap h count_loc (get_heap h count_loc).+1)
  by exact: heap_cache_put hc.
have [old [ho ht]] := frozen_hash_answer _ _ _ _ _ hc1 hs.
exists old; split; first exact ho.
by move: ht; rewrite get_set_heap_neq.
Qed.

End FrozenHashValues.

Section FrozenEntriesValues.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Lemma frozen_entries_tape log t :
  completed_preserves (fun h => get_heap h (tape_loc F) = t)
    (itsr_trace.read_entries F E parse true log).
Proof.
elim: log => [|x log ih]; first by move=> h he out /in_dunit ->.
cbn [itsr_trace.read_entries].
apply: completed_preserves_bind (frozen_hash_tape F _ _ t) _.
move=> y; apply: completed_preserves_bind ih _.
by move=> entries h he out /in_dunit ->.
Qed.

Definition assigned_entries (origins : chMap (hash_input F) slot)
    (tape : chMap slot (kh_N F)) x :=
  if getm origins x is Some s then
    if getm tape s is Some y then parse x.2 y else fset0 else fset0.
Definition tape_entries h log :=
  (\bigcup_(x <- log) assigned_entries (get_heap h (origins_loc F))
    (get_heap h (tape_loc F)) x)%fset.

Lemma frozen_entries_answer log h entries h' : heap_cache F h ->
  (forall x, x \in log -> getm (get_heap h (origins_loc F)) x != None) ->
  (Some entries, h') \in dinsupp
    (completed_run (itsr_trace.read_entries F E parse true log) h) ->
  entries = tape_entries h log.
Proof.
elim: log h entries h' => [|x log ih] h entries h' hc hr.
- move=> /in_dunit [-> _]; by rewrite /tape_entries big_nil.
- have hx := hr x (mem_head x log).
  case ho : (getm (get_heap h (origins_loc F)) x) => [s|] in hx; last by [].
  cbn [itsr_trace.read_entries].
  rewrite completed_run_bind (read_hash_registered F true _ x h s ho).
  move=> /dinsupp_dlet [[[y|] h1] hy hout].
  + have hc1 := frozen_read_cache F s x h hc ho (Some y, h1) hy.
    have he1 := read_value_get F true s x h (origins_loc F) (Some y, h1) erefl erefl hy.
    have ht1 := frozen_read_tape F s x _ h erefl (Some y, h1) hy.
    have hxy := frozen_read_answer F s x h y h1 hc ho hy.
    have hr1 : forall z, z \in log -> getm (get_heap h1 (origins_loc F)) z != None.
    { move=> z hz; rewrite he1; apply: hr; by rewrite inE hz orbT. }
    move: hout; rewrite -in_dinsupp completed_run_bind
      => /dinsupp_dlet [[[es|] h2] he hout].
    * have hrest := ih h1 es h2 hc1 hr1 he.
      move: hout; rewrite -in_dinsupp => /in_dunit [-> _].
      by rewrite hrest /tape_entries big_cons he1 ht1 /assigned_entries ho hxy.
    * by move: hout; rewrite -in_dinsupp => /in_dunit [].
  + by move: hout; rewrite -in_dinsupp => /in_dunit [].
Qed.

End FrozenEntriesValues.
End itsr_frozen_answers.
