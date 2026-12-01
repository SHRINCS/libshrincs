(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_certificate

    A fixed injection of direct origins into challenge times has a prefix
    predicate and a remaining-key probability potential. Failed prefixes
    cannot be repaired by later first pulls. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_history itsr_query_update.
From mathcomp Require Import reals.

Import PackageNotation games.itsr itsr_trace itsr_history itsr_query_update
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.
#[local] Open Scope set_scope.

Module itsr_certificate.
Section Certificate.
Context (I : finType) (idx tau : I -> nat).

Definition pull_prefix n (pulls : chMap 'nat 'nat) :=
  [forall a, (tau a < n)%nat ==> (getm pulls (idx a) == Some (tau a))].
Definition pull_remaining n := #|[set a : I | (n <= tau a)%nat]|.
Definition pull_certificate (pulls : chMap 'nat 'nat) :=
  [forall a, getm pulls (idx a) == Some (tau a)].

Lemma pull_prefix_zero pulls : pull_prefix 0 pulls.
Proof. apply/forallP=> a; by rewrite ltn0. Qed.

Lemma pull_remaining_zero : pull_remaining 0 = #|I|.
Proof.
rewrite /pull_remaining; apply: eq_card => a.
by rewrite !inE leq0n.
Qed.

Lemma pull_remaining_step_none n :
  (forall a, tau a != n) -> pull_remaining n = pull_remaining n.+1.
Proof.
move=> hn; apply: eq_card => a.
by rewrite !inE leq_eqVlt eq_sym (negbTE (hn a)) /=.
Qed.

Lemma pull_remaining_step_some n a : injective tau -> tau a = n ->
  pull_remaining n = (pull_remaining n.+1).+1.
Proof.
move=> ht ha.
have hs : [set b : I | (n <= tau b)%nat] =
    a |: [set b : I | (n.+1 <= tau b)%nat].
{ apply/setP=> b; rewrite !inE leq_eqVlt.
  have he : (n == tau b) = (b == a).
  { by rewrite -ha (inj_eq ht) eq_sym. }
  by rewrite he. }
by rewrite /pull_remaining hs cardsU1 inE ha ltnn /= add1n.
Qed.

Lemma pull_prefix_update n s pulls :
  pull_prefix n.+1 (pull_update n s pulls) -> pull_prefix n pulls.
Proof.
move=> /forallP hp; apply/forallP=> a; apply/implyP=> ha.
have hs := implyP (hp a) (leq_trans ha (leqnSn n)).
by move: hs; rewrite (pull_update_before n s pulls (idx a) (tau a) ha).
Qed.

Lemma pull_certificate_complete n pulls :
  pulls_bounded n pulls -> pull_certificate pulls ->
  pull_prefix n pulls /\ pull_remaining n = 0%nat.
Proof.
move=> hb /forallP he; split.
- apply/forallP=> a; apply/implyP=> _; exact: he.
- apply/eqP; rewrite cards_eq0; apply/eqP/setP=> a.
  rewrite !inE; apply/negP=> hn.
  have := hb (idx a) (tau a) (eqP (he a)).
  by rewrite ltnNge hn.
Qed.

Context (eps : Axioms.R).
Definition pull_value n pulls :=
  if pull_prefix n pulls then eps ^+ pull_remaining n else 0.
Definition pull_potential h :=
  pull_value (get_heap h itsr_count_loc) (get_heap h pulls_loc).

Lemma pull_value_ge0 n pulls : 0 <= eps -> 0 <= pull_value n pulls.
Proof.
move=> he; rewrite /pull_value; case: pull_prefix.
- exact: exprn_ge0 he.
- exact: lexx.
Qed.

Lemma pull_value_complete n pulls : 0 <= eps -> pulls_bounded n pulls ->
  (pull_certificate pulls)%:R <= pull_value n pulls.
Proof.
move=> he hb; case hc : (pull_certificate pulls).
- have [hp hr] := pull_certificate_complete n pulls hb hc.
  by rewrite /pull_value hp hr expr0.
- exact: pull_value_ge0.
Qed.

Lemma pull_value_zero pulls : pull_value 0 pulls = eps ^+ #|I|.
Proof. by rewrite /pull_value pull_prefix_zero pull_remaining_zero. Qed.

Lemma pull_value_failed n s pulls : ~~ pull_prefix n pulls ->
  pull_value n.+1 (pull_update n s pulls) = 0.
Proof.
move=> hn; rewrite /pull_value; case hp : pull_prefix => //.
have := pull_prefix_update n s pulls hp; by rewrite (negbTE hn).
Qed.

Lemma pull_potential_transfer h h' :
  get_heap h' itsr_count_loc = get_heap h itsr_count_loc ->
  get_heap h' pulls_loc = get_heap h pulls_loc ->
  pull_potential h' = pull_potential h.
Proof. by move=> hc hp; rewrite /pull_potential hc hp. Qed.

Lemma pull_potential_put h (l : Location) (v : l) :
  itsr_count_loc.1 != l.1 -> pulls_loc.1 != l.1 ->
  pull_potential (set_heap h l v) = pull_potential h.
Proof.
move=> hc hp; apply: pull_potential_transfer; exact: get_set_heap_neq.
Qed.

End Certificate.
End itsr_certificate.
