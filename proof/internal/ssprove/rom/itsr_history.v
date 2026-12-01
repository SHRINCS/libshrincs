(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_history

    Recorded first pulls have distinct, strictly past challenge indices. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_registers itsr_entries itsr_charged itsr_queries itsr_checks
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_registers
  itsr_entries itsr_charged itsr_queries itsr_checks.
#[local] Open Scope package_scope.

Module itsr_history.

Definition pulls_bounded (n : nat) (pulls : chMap 'nat 'nat) :=
  forall i j, getm pulls i = Some j -> (j < n)%nat.
Definition pulls_unique (pulls : chMap 'nat 'nat) :=
  forall i k j, getm pulls i = Some j -> getm pulls k = Some j -> i = k.
Definition pull_history h :=
  pulls_bounded (get_heap h itsr_count_loc) (get_heap h pulls_loc) /\
  pulls_unique (get_heap h pulls_loc).

Lemma pull_history_empty : pull_history empty_heap.
Proof.
rewrite /pull_history !get_empty_heap; split; by move=> i j; rewrite emptymE.
Qed.

Lemma pulls_bounded_mono n n' pulls :
  (n <= n')%nat -> pulls_bounded n pulls -> pulls_bounded n' pulls.
Proof. move=> hn hp i j hj; exact: leq_trans (hp i j hj) hn. Qed.

Lemma pulls_set_new n pulls i :
  pulls_bounded n pulls -> pulls_unique pulls ->
  pulls_bounded n.+1 (setm pulls i n) /\ pulls_unique (setm pulls i n).
Proof.
move=> hb hu; split.
- move=> a j; rewrite setmE; case ha : (a == i).
  + by move=> [<-].
  + move=> he; exact: leq_trans (hb a j he) (leqnSn n).
- move=> a b j; rewrite !setmE.
  case ha : (a == i); case hb' : (b == i).
  + by move=> _ _; rewrite (eqP ha) (eqP hb').
  + move=> [<-] he.
    have := hb b n he; by rewrite ltnn.
  + move=> he [hj].
    have := hb a j he; by rewrite -hj ltnn.
  + exact: hu.
Qed.

Lemma pull_history_transfer h h' :
  get_heap h' pulls_loc = get_heap h pulls_loc ->
  get_heap h' itsr_count_loc = get_heap h itsr_count_loc ->
  pull_history h -> pull_history h'.
Proof. by move=> hp hc; rewrite /pull_history hp hc. Qed.

Lemma pull_history_put h (l : Location) (v : l) :
  pulls_loc.1 != l.1 -> itsr_count_loc.1 != l.1 ->
  pull_history h -> pull_history (set_heap h l v).
Proof.
move=> hp hc; apply: pull_history_transfer;
  [exact: get_set_heap_neq | exact: get_set_heap_neq].
Qed.

Lemma pull_history_tick h : pull_history h ->
  pull_history (set_heap h itsr_count_loc (get_heap h itsr_count_loc).+1).
Proof.
move=> [hb hu]; rewrite /pull_history get_set_heap_eq get_set_heap_neq //.
split; last exact hu.
exact: pulls_bounded_mono (leqnSn _) hb.
Qed.

Lemma record_pull_history j s h :
  get_heap h itsr_count_loc = j.+1 ->
  pulls_bounded j (get_heap h pulls_loc) -> pulls_unique (get_heap h pulls_loc) ->
  forall out, out \in dinsupp (completed_run (record_pull j s) h) -> pull_history out.2.
Proof.
move=> hc hb hu out.
have hi : pull_history h.
{ rewrite /pull_history hc; split; last exact hu.
  exact: pulls_bounded_mono (leqnSn _) hb. }
rewrite /record_pull; case: s => [b i] /=; case: b; first by move=> /in_dunit ->.
cbn [completed_run]; case: getm => [old|]; first by move=> /in_dunit ->.
move=> /in_dunit -> /=.
rewrite /pull_history get_set_heap_eq get_set_heap_neq // hc.
exact: pulls_set_new hb hu.
Qed.

Section PullHistory.
Context (F : khf).

Lemma query_history p m : completed_preserves pull_history (query_body F p m).
Proof.
move=> h hi out; rewrite /query_body; cbn [completed_run].
rewrite completed_assert; case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
cbn [completed_run]; rewrite completed_assert.
case hc : (get_heap h itsr_count_loc < p)%nat; last by move=> /in_dunit ->.
cbn [completed_run].
have htick := pull_history_tick h hi.
set h0 := set_heap h itsr_count_loc (get_heap h itsr_count_loc).+1 in htick *.
move=> /completed_dist_support [->|[k hout]]; first exact htick.
move: hout; rewrite completed_run_bind => /dinsupp_dlet [[[old|] h1] hreg htail].
2: by have := register_total F _ _ h0 (None, h1) hreg.
have hc1 := register_get F _ _ h0 itsr_count_loc (Some old, h1) erefl hreg.
have hp1 := register_get F _ _ h0 pulls_loc (Some old, h1) erefl hreg.
have hc' : get_heap h1 itsr_count_loc = (get_heap h itsr_count_loc).+1.
{ by rewrite hc1 /h0 get_set_heap_eq. }
have hp' : get_heap h1 pulls_loc = get_heap h pulls_loc.
{ by rewrite hp1 /h0 get_set_heap_neq. }
have hb : pulls_bounded (get_heap h itsr_count_loc) (get_heap h1 pulls_loc).
{ rewrite hp'; exact hi.1. }
have hu : pulls_unique (get_heap h1 pulls_loc) by rewrite hp'; exact hi.2.
move: htail; rewrite -in_dinsupp completed_run_bind => /dinsupp_dlet [[[u|] h2] hpull htail].
- have hi2 := record_pull_history _ _ h1 hc' hb hu (Some u, h2) hpull.
  move: htail; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: pull_history_put hi2.
- have hi2 := record_pull_history _ _ h1 hc' hb hu (None, h2) hpull.
  move: htail; rewrite -in_dinsupp => /in_dunit -> /=.
  exact hi2.
Qed.

Lemma charged_history frozen q x : completed_preserves pull_history (charged_read F frozen q x).
Proof.
move=> h hi out hout.
apply: (pull_history_transfer h out.2 _ _ hi).
- exact: (charged_read_get F frozen q x h pulls_loc out erefl erefl erefl erefl hout).
- exact: (charged_read_get F frozen q x h itsr_count_loc out erefl erefl erefl erefl hout).
Qed.

Lemma hash_history frozen q x : completed_preserves pull_history (hash_body F frozen q x).
Proof.
move=> h hi out; rewrite /hash_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
exact: (charged_history frozen q x h hi out).
Qed.

Context (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Lemma entries_history frozen log :
  completed_preserves pull_history (itsr_trace.read_entries F E parse frozen log).
Proof.
move=> h hi out hout.
apply: (pull_history_transfer h out.2 _ _ hi).
- exact: (entries_get F E parse frozen log h pulls_loc out erefl erefl erefl hout).
- exact: (entries_get F E parse frozen log h itsr_count_loc out erefl erefl erefl hout).
Qed.

Lemma check_tail_history frozen q b x log :
  completed_preserves pull_history (check_tail F E parse frozen q b x log).
Proof.
rewrite /check_tail.
apply: completed_preserves_bind (charged_history frozen q x) _.
move=> y; apply: completed_preserves_bind (entries_history frozen log) _.
move=> entries h hi out /= /in_dunit -> /=.
exact: pull_history_put hi.
Qed.

Lemma check_history frozen q b x :
  completed_preserves pull_history (check_body F E parse frozen q b x).
Proof.
move=> h hi out; rewrite /check_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
cbn [completed_run].
apply: (check_tail_history frozen q b x _ _ _ out).
apply: pull_history_put _; try exact erefl.
apply: pull_history_put hi; try exact erefl.
Qed.

Lemma oracle_history frozen p q b o (x : src o) :
  fhas (I_ITSR_rom F) o ->
  completed_preserves pull_history (resolve (trace_game F E parse frozen p q b) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve; exact: query_history.
- rewrite check_resolve; exact: check_history.
- rewrite hash_resolve; exact: hash_history.
Qed.

End PullHistory.
End itsr_history.
