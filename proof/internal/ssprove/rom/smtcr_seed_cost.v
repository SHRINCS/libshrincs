(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_seed_cost

    Revelation spends the pre-revelation seed-guessing budget once. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_semantics
  smtcr_phase smtcr_numeric smtcr_seed_kernel smtcr_cost
  completion completed_invariant completed_potential.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section SeedCost.
Context (T : thf) (q N : nat) (hN : (0 < N)%nat).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).
Context (lossPP : LosslessCode (th_dPP T)).

Lemma seed_set_budget h : numeric T q h ->
  (size (fset (get_heap h (seeds_loc T))) + (q - get_heap h count_loc) <= q)%nat.
Proof.
move=> [hs hc].
apply: leq_trans (leq_add (leq_trans (size_fset _) hs) (leqnn _)) _.
by rewrite subnKC.
Qed.

Lemma reveal_seed_cost h pp :
  cost T q N (reveal_heap T (set_heap h (tcr_pp_loc T) (Some pp)) pp) =
  if get_heap h hit_loc || (pp \in get_heap h (seeds_loc T))
  then 1 else (q - get_heap h count_loc)%:R / N%:R.
Proof.
rewrite /cost /reveal_heap /bad; tcr_heap.
by [].
Qed.

Lemma cost_reveal C h : state_inv T C h -> phase_inv T h -> numeric T q h ->
  contracts (cost T q N)
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp) h.
Proof.
move=> hi hp hn F hf.
rewrite (shadow_reveal_run T lossPP).
case hr: (get_heap h tcr_rev_loc).
- have hs := phase_seed T C h hi hr.
  case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
  rewrite he dlet_unit_ext.
  apply: le_trans (hf _) _.
  by rewrite /= /cost /reveal_heap /bad; tcr_heap; rewrite hr.
- have [hseed hhit] := hp hr.
  rewrite hseed dlet_dlet_ext.
  under eq_dlet do rewrite dlet_unit_ext.
  rewrite /cost hr.
  apply: le_trans (finite_sample_point_le N hN (th_PP T) (th_dPP T)
    encPP injPP unifPP (fset (get_heap h (seeds_loc T)))
    ((q - get_heap h count_loc)%:R / N%:R) _ true _ _) _.
  + by rewrite divr_ge0 ?ler0n.
  + move=> pp hpp.
    apply: le_trans (hf _) _.
    rewrite /= reveal_seed_cost hhit /=.
    by move: hpp; rewrite in_fset => /negbTE ->.
  + rewrite -mulrDl -natrD.
    apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
    rewrite ler_nat; exact: seed_set_budget hn.
Qed.

Lemma deferred_bad_cost h : phase_inv T h -> numeric T q h ->
  dmargin (bad T) (defer_seed T h) true <= cost T q N h.
Proof.
move=> hp hn.
rewrite /defer_seed /cost.
case hr: (get_heap h tcr_rev_loc).
- rewrite dmarginE dlet_unit_ext dunit1E.
  case: (bad T h) => /=; by rewrite ?lexx ?divr_ge0 ?ler0n.
- have [hseed hhit] := hp hr.
  rewrite dmarginE dlet_dmargin_ext.
  apply: le_trans (finite_sample_point_le N hN (th_PP T) (th_dPP T)
    encPP injPP unifPP (fset (get_heap h (seeds_loc T))) 0 _ true (lexx 0) _) _.
  + move=> pp hpp.
    rewrite /bad get_set_heap_neq // get_set_heap_eq get_set_heap_neq // hhit /=.
    move: hpp; rewrite in_fset => /negbTE ->.
    by rewrite dunit1E.
  + rewrite addr0.
    apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
    rewrite ler_nat.
    have [hs hc] := hn.
    exact: leq_trans (size_fset _) (leq_trans hs hc).
Qed.

End SeedCost.
