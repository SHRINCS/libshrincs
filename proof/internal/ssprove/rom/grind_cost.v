(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_cost

    A decoded candidate can collide with at most one registered target. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow grind_state grind_post grind_semantics smtcr_shadow
  smtcr_state smtcr_invariant smtcr_cost completion completed_potential.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state
  grind_post grind_semantics GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Cost.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)) (q N : nat).

Definition collision_set h (x : hash_input T) : {fset th_N T} :=
  if decode (x.1.2, x.2) is Some (a, _) then
    if getm (get_heap h (targets_loc T Mb)) a is Some (_, y0)
    then [fset y0] else fset0 else fset0.

Lemma collision_set_size h x : (size (collision_set h x) <= 1)%nat.
Proof.
rewrite /collision_set.
case: (decode (x.1.2, x.2)) => [[a m]|]; last by rewrite sizes0.
case: (getm (get_heap h (targets_loc T Mb)) a) => [[m0 y0]|];
  by rewrite ?fsetU0 ?sizes1 ?sizes0.
Qed.

Lemma collision_set_miss h x y : y \notin collision_set h x ->
  collision T Mb decode (get_heap h (tcr_pp_loc T))
    (get_heap h (targets_loc T Mb)) x y = false.
Proof.
rewrite /collision_set /collision.
case: (decode (x.1.2, x.2)) => [[a m]|];
  last by case: (get_heap h (tcr_pp_loc T)).
case: (getm (get_heap h (targets_loc T Mb)) a) => [[m0 y0]|];
  last by case: (get_heap h (tcr_pp_loc T)).
rewrite fsetU0 in_fset1 => /negbTE hy.
case: (get_heap h (tcr_pp_loc T)) => [pp|] //.
by rewrite hy andbF.
Qed.

Context (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (lossN : LosslessCode (th_dN T)).

Lemma cost_paid h x (F : option (th_N T) * heap -> {distr bool / Axioms.R}) :
  state_inv T Mb C anchor enc decode h -> get_heap h tcr_rev_loc = true -> ~~ bad T h ->
  (forall out, F out true <= cost T q N out.2) ->
  (\dlet_(out <- completed_run
    (y ← read_hash T x ;; mark T Mb decode x y ;; ret y) h) F out) true <=
  1 / N%:R + (q - get_heap h count_loc)%:R / N%:R.
Proof.
move=> hi hr hb hf.
rewrite (shadow_paid_read_run T Mb decode lossN).
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- rewrite dlet_unit_ext.
  apply: le_trans (hf (Some y, mark_heap T Mb decode h x y)) _.
  have hc := table_clean T Mb C anchor enc decode h hi hr hb x y he.
  rewrite /= /cost /mark_heap /bad; tcr_heap.
  rewrite hc orbF -/(bad T h) (negbTE hb) hr.
  by rewrite lerDr divr_ge0 ?ler0n.
- rewrite dlet_dlet_ext.
  under eq_dlet do rewrite dlet_unit_ext.
  set S := collision_set h x.
  apply: le_trans (finite_sample_point_le N hN (th_N T) (th_dN T) encN injN unifN
    S ((q - get_heap h count_loc)%:R / N%:R) _ true _ _) _.
  + by rewrite divr_ge0 ?ler0n.
  + move=> y hy.
    apply: le_trans (hf _) _.
    have hc := collision_set_miss h x y hy.
    rewrite /= /cost /mark_heap /bad; tcr_heap.
    by rewrite hc orbF -/(bad T h) (negbTE hb) hr.
  + rewrite lerD2r.
    apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
    rewrite -[1%R]/(1%:R) ler_nat /S.
    exact: collision_set_size.
Qed.

End Cost.
