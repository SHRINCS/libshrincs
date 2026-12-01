(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_query_update

    A challenge has one random key draw and an explicit deterministic
    update. A new pull at time j requires a previously assigned direct origin. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_registers itsr_queries itsr_history completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_registers itsr_queries itsr_history.
#[local] Open Scope package_scope.

Module itsr_query_update.

Definition pull_update j (s : slot) (pulls : chMap 'nat 'nat) :=
  if s.1 then pulls else
  if getm pulls s.2 is Some _ then pulls else setm pulls s.2 j.

Definition pulled_heap j (s : slot) h :=
  if s.1 then h else
  if getm (get_heap h pulls_loc) s.2 is Some _ then h
  else set_heap h pulls_loc (setm (get_heap h pulls_loc) s.2 j).

Lemma record_pull_run j s h :
  completed_run (record_pull j s) h = dunit (Some tt, pulled_heap j s h).
Proof.
rewrite /record_pull /pulled_heap; case: s => [b i] /=; case: b => //.
cbn [completed_run]; by case: getm.
Qed.

Lemma pulled_heap_get j s h (l : Location) : l.1 != pulls_loc.1 ->
  get_heap (pulled_heap j s h) l = get_heap h l.
Proof.
move=> hl; rewrite /pulled_heap; case: s => [b i] /=; case: b => //.
case: getm => [old|] //; exact: get_set_heap_neq.
Qed.

Lemma pulled_heap_pulls j s h :
  get_heap (pulled_heap j s h) pulls_loc = pull_update j s (get_heap h pulls_loc).
Proof.
rewrite /pulled_heap /pull_update; case: s => [b i] /=; case: b => //.
case: (getm (get_heap h pulls_loc) i) => [old|]; first by [].
by rewrite get_set_heap_eq.
Qed.

Lemma pull_update_before j s pulls i t : (t < j)%nat ->
  (getm (pull_update j s pulls) i == Some t) = (getm pulls i == Some t).
Proof.
move=> ht; rewrite /pull_update; case: s => [b a] /=; case: b => //.
case ha : (getm pulls a) => [old|] //.
rewrite setmE; case hia : (i == a); last by [].
rewrite (eqP hia) ha /= eq_sym.
apply/idP/idP.
apply/negP=>/eqP [he].
by move: ht; rewrite he ltnn.
Qed.

Lemma pull_update_new j s pulls i :
  pulls_bounded j pulls -> getm (pull_update j s pulls) i = Some j -> s = direct_slot i.
Proof.
move=> hb; rewrite /pull_update; case: s => [b a] /=; case: b.
- move=> he; have := hb i j he; by rewrite ltnn.
- case ha : (getm pulls a) => [old|].
  + move=> he; have := hb i j he; by rewrite ltnn.
  + rewrite setmE; case hia : (i == a).
    * move=> _; by rewrite (eqP hia).
    * move=> he; have := hb i j he; by rewrite ltnn.
Qed.

Section QueryUpdate.
Context (F : khf).

Definition registered_slot s x h := odflt s (getm (get_heap h (origins_loc F)) x).
Definition registered_heap s x h :=
  if getm (get_heap h (origins_loc F)) x is Some _ then h
  else set_heap h (origins_loc F) (setm (get_heap h (origins_loc F)) x s).

Definition query_update j k m h :=
  let h0 := set_heap h itsr_count_loc j.+1 in
  let s := registered_slot (challenge_slot j) (k, m) h0 in
  let h1 := registered_heap (challenge_slot j) (k, m) h0 in
  let h2 := pulled_heap j s h1 in
  set_heap h2 (itsr_log_loc F) (rcons (get_heap h2 (itsr_log_loc F)) (k, m)).

Lemma register_run_pair s x h :
  completed_run (register F s x) h =
  dunit (Some (registered_slot s x h), registered_heap s x h).
Proof. rewrite register_run /registered_slot /registered_heap; by case: getm. Qed.

Lemma registered_heap_get s x h (l : Location) : l.1 != (origins_loc F).1 ->
  get_heap (registered_heap s x h) l = get_heap h l.
Proof.
move=> hl; rewrite /registered_heap; case: getm => [old|] //.
exact: get_set_heap_neq.
Qed.

Lemma query_update_count j k m h :
  get_heap (query_update j k m h) itsr_count_loc = j.+1.
Proof.
rewrite /query_update get_set_heap_neq // pulled_heap_get // registered_heap_get //.
by rewrite get_set_heap_eq.
Qed.

Lemma query_update_pulls j k m h :
  get_heap (query_update j k m h) pulls_loc =
  pull_update j (odflt (challenge_slot j) (getm (get_heap h (origins_loc F)) (k, m)))
    (get_heap h pulls_loc).
Proof.
rewrite /query_update get_set_heap_neq // pulled_heap_pulls registered_heap_get //.
rewrite /registered_slot !get_set_heap_neq //.
Qed.

Lemma query_run (hk : LosslessCode (kh_dK F)) p m h :
  completed_run (query_body F p m) h =
  if ~~ get_heap h itsr_done_loc && (get_heap h itsr_count_loc < p)%nat then
    \dlet_(k <- Pr_fst (kh_dK F))
      dunit (Some k, query_update (get_heap h itsr_count_loc) k m h)
  else dunit (None, h).
Proof.
rewrite /query_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by [].
cbn [completed_run]; rewrite completed_assert.
case: (get_heap h itsr_count_loc < p)%nat; last by [].
cbn [completed_run]; rewrite completed_dist_bind.
apply: eq_dlet => k.
rewrite completed_run_bind register_run_pair dlet_unit_ext /=.
rewrite completed_run_bind record_pull_run dlet_unit_ext /=.
by [].
Qed.

Lemma query_update_gate j k m h i :
  pulls_bounded j (get_heap h pulls_loc) ->
  getm (get_heap (query_update j k m h) pulls_loc) i = Some j ->
  getm (get_heap h (origins_loc F)) (k, m) = Some (direct_slot i).
Proof.
move=> hb; rewrite query_update_pulls => he.
have hs := pull_update_new j _ _ i hb he.
case ho : (getm (get_heap h (origins_loc F)) (k, m)) => [s|].
- by move: hs; rewrite ho /= => ->.
- by move: hs; rewrite ho /challenge_slot /direct_slot.
Qed.

End QueryUpdate.
End itsr_query_update.
