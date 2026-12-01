(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_cost

    A single probability potential pays for hidden-seed guesses before
    revelation and collision candidates afterward. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_post
  smtcr_sticky smtcr_semantics smtcr_phase smtcr_numeric smtcr_seed_kernel
  completion completed_invariant completed_potential.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Lemma finite_sample_point_le (N : nat) (hN : (0 < N)%nat)
    (D : choice_type) (d : dist D) (enc : 'I_N -> D) (hinj : injective enc)
    (hu : Pr_fst d = dmargin enc (uniform N).π2)
    (S : {fset D}) (c : Axioms.R) {B : choiceType}
    (F : D -> {distr B / Axioms.R}) z :
  0 <= c -> (forall y, y \notin S -> F y z <= c) ->
  (\dlet_(y <- Pr_fst d) F y) z <= (size S)%:R / N%:R + c.
Proof.
move=> hc hf.
have hb := finite_sample_split_le N hN D d enc hinj hu S c z F
  (fun _ => dnull) hc.
have hz : (\dlet_(_ <- Pr_fst d) dnull) z = 0.
{ apply: dlet_at0 => y; exact: dnullE. }
rewrite hz subr0 in hb.
apply: le_trans (ler_norm _) (hb _) => y hy.
by rewrite dnullE subr0 ger0_norm ?ge0_mu //; apply: hf.
Qed.

Section Cost.
Context (T : thf) (q N : nat).

Definition cost h : Axioms.R :=
  if get_heap h tcr_rev_loc then
    if bad T h then 1 else (q - get_heap h count_loc)%:R / N%:R
  else q%:R / N%:R.

Lemma cost_nonnegative h : 0 <= cost h.
Proof.
rewrite /cost; case: (get_heap h tcr_rev_loc); last by rewrite divr_ge0 ?ler0n.
case: (bad T h); by rewrite ?ler01 ?divr_ge0 ?ler0n.
Qed.

Lemma cost_put h l v : l.1 != tcr_rev_loc.1 -> l.1 != count_loc.1 ->
  l.1 != (tcr_pp_loc T).1 -> l.1 != (seeds_loc T).1 -> l.1 != hit_loc.1 ->
  cost (set_heap h l v) = cost h.
Proof.
move=> hr hc hp hs hb.
have hr' : tcr_rev_loc.1 != l.1 by rewrite eq_sym.
have hc' : count_loc.1 != l.1 by rewrite eq_sym.
by rewrite /cost get_set_heap_neq // bad_put // get_set_heap_neq.
Qed.

Lemma cost_read x h : contracts cost (read_hash T x) h.
Proof.
apply: contracts_constant (cost_nonnegative h) _ => out.
rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: lexx.
move: ho => /in_dunit -> /=.
by rewrite cost_put.
Qed.

Lemma cost_row x h : contracts cost (read_row T false x) h.
Proof.
apply: contracts_constant (cost_nonnegative h) _ => out.
rewrite /read_row /=.
case: (getm (row_table T (get_heap h (row_loc T))) x) => [y|];
  first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: lexx.
move: ho => /in_dunit -> /=.
by rewrite cost_put.
Qed.

Lemma cost_bad {A : choiceType} (c : raw_code A) h :
  get_heap h tcr_rev_loc = true -> bad T h -> contracts cost c h.
Proof.
move=> hr hb F hf.
rewrite /cost hr hb.
exact: le1_mu1.
Qed.

Lemma collision_set_size h (x : hash_input T) :
  (size (if getm (get_heap h (targets_loc T)) x.1.2 is Some (_, y0)
    then [fset y0] else fset0) <= 1)%nat.
Proof.
case: (getm (get_heap h (targets_loc T)) x.1.2) => [[m0 y0]|];
  by rewrite ?fsetU0 ?sizes1 ?sizes0.
Qed.

Lemma collision_set_miss h x y :
  y \notin (if getm (get_heap h (targets_loc T)) x.1.2 is Some (_, y0)
    then [fset y0] else fset0) ->
  collision T (get_heap h (tcr_pp_loc T)) (get_heap h (targets_loc T)) x y = false.
Proof.
rewrite /collision.
case: (getm (get_heap h (targets_loc T)) x.1.2) => [[m0 y0]|]; last by case: (get_heap h (tcr_pp_loc T)).
rewrite fsetU0 in_fset1 => /negbTE hy.
case: (get_heap h (tcr_pp_loc T)) => [pp|] //.
by rewrite hy andbF.
Qed.

Context (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (lossN : LosslessCode (th_dN T)).

Lemma cost_paid C h x (F : option (th_N T) * heap -> {distr bool / Axioms.R}) :
  state_inv T C h -> get_heap h tcr_rev_loc = true -> ~~ bad T h ->
  (forall out, F out true <= cost out.2) ->
  (\dlet_(out <- completed_run
    (y ← read_hash T x ;; mark T x y ;; ret y) h) F out) true <=
  1 / N%:R + (q - get_heap h count_loc)%:R / N%:R.
Proof.
move=> hi hr hb hf.
rewrite (shadow_paid_read_run T lossN).
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- rewrite dlet_unit_ext.
  apply: le_trans (hf (Some y, mark_heap T h x y)) _.
  have hc := table_clean T C h hi hr hb x y he.
  rewrite /= /cost /mark_heap /bad; tcr_heap.
  rewrite hc orbF -/(bad T h) (negbTE hb) hr.
  by rewrite lerDr divr_ge0 ?ler0n.
- rewrite dlet_dlet_ext.
  under eq_dlet do rewrite dlet_unit_ext.
  set S := if getm (get_heap h (targets_loc T)) x.1.2 is Some (_, y0)
    then [fset y0] else fset0.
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
    case: (getm (get_heap h (targets_loc T)) x.1.2) => [[m0 y0]|];
      by rewrite ?fsetU0 ?sizes1 ?sizes0.
Qed.

End Cost.
