(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_query_potential

    A marked challenge can advance its certificate only by drawing the
    key of the unique input assigned to the marked direct origin. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_history itsr_query_update itsr_queries itsr_table
  itsr_certificate itsr_pull completed_potential completion smud_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_trace itsr_history itsr_query_update
  itsr_queries itsr_table itsr_certificate
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Module itsr_query_potential.
Section QueryContract.
Context (F : khf) (I : finType) (idx tau : I -> nat) (eps : Axioms.R).
Context (heps : 0 <= eps) (htau : injective tau).

Lemma query_potential_bound j k m h :
  pull_potential I idx tau eps (query_update F j k m h) <=
    eps ^+ pull_remaining I tau j.+1.
Proof.
rewrite /pull_potential query_update_count /pull_value.
case: pull_prefix; [exact: lexx | exact: exprn_ge0 heps].
Qed.

Lemma query_potential_failed j k m h :
  ~~ pull_prefix I idx tau j (get_heap h pulls_loc) ->
  pull_potential I idx tau eps (query_update F j k m h) = 0.
Proof.
move=> hn; rewrite /pull_potential query_update_count query_update_pulls.
exact: pull_value_failed hn.
Qed.

Lemma query_potential_gate j k m h a :
  tau a = j -> pulls_bounded j (get_heap h pulls_loc) ->
  getm (get_heap h (origins_loc F)) (k, m) != Some (direct_slot (idx a)) ->
  pull_potential I idx tau eps (query_update F j k m h) = 0.
Proof.
move=> ha hb hn; rewrite /pull_potential query_update_count /pull_value.
case hp : pull_prefix => //.
have hlt : (tau a < j.+1)%nat by rewrite ha.
have he := eqP (implyP (forallP hp a) hlt).
rewrite ha in he.
have hg := query_update_gate F j k m h (idx a) hb he.
by rewrite hg eqxx in hn.
Qed.

Context (hk : LosslessCode (kh_dK F))
  (hpoint : forall k, Pr_fst (kh_dK F) k <= eps).

Lemma query_contract p m h :
  origin_unique F (get_heap h (origins_loc F)) ->
  pulls_bounded (get_heap h itsr_count_loc) (get_heap h pulls_loc) ->
  contracts (pull_potential I idx tau eps) (query_body F p m) h.
Proof.
move=> hu hb f hf.
rewrite (query_run F hk).
case: (~~ get_heap h itsr_done_loc && (get_heap h itsr_count_loc < p)%nat).
2: by rewrite dlet_unit_ext; exact: hf.
rewrite dlet_dlet_ext.
set j := get_heap h itsr_count_loc in hb *.
have hv : forall k,
    f (Some k, query_update F j k m h) true <=
      eps ^+ pull_remaining I tau j.+1.
{ move=> k.
  apply: (le_trans (hf (Some k, query_update F j k m h))).
  exact: query_potential_bound. }
case hp : (pull_prefix I idx tau j (get_heap h pulls_loc)).
2: { rewrite /pull_potential /pull_value hp.
     apply: dlet_support_le (lexx _) _ => k _.
     rewrite dlet_unit_ext.
     have hzero := query_potential_failed j k m h (negbT hp).
     have := hf (Some k, query_update F j k m h).
     by rewrite /= hzero. }
rewrite /pull_potential /pull_value hp.
case ht : [exists a, tau a == j].
2: { have hn : forall a, tau a != j.
     { move=> a; apply/negP=> ha; move: ht.
       have -> : [exists a, tau a == j] by apply/existsP; exists a.
       by []. }
     rewrite (pull_remaining_step_none I tau j hn).
     apply: dlet_support_le (exprn_ge0 _ heps) _ => k _.
     rewrite dlet_unit_ext; exact: hv. }
move/existsP: ht => [a /eqP ha].
rewrite (pull_remaining_step_some I tau j a htau ha) exprS.
case: (boolp.pselect (exists z,
  getm (get_heap h (origins_loc F)) z = Some (direct_slot (idx a))))
  => [[z hz]|hn].
- have hf0 : forall k, k != z.1 ->
      f (Some k, query_update F j k m h) true = 0.
  { move=> k hne.
    have hg : getm (get_heap h (origins_loc F)) (k, m) !=
        Some (direct_slot (idx a)).
    { apply/eqP=> he.
      have hx := hu (k, m) z (direct_slot (idx a)) he hz.
      have he' : k = z.1 := congr1 fst hx.
      by rewrite he' eqxx in hne. }
    have hzero := query_potential_gate j k m h a ha hb hg.
    apply/eqP; rewrite eq_le; apply/andP; split; last exact: ge0_mu.
    have := hf (Some k, query_update F j k m h).
    by rewrite /= hzero. }
  have heq : (\dlet_(k <- Pr_fst (kh_dK F))
      \dlet_(out <- dunit (Some k, query_update F j k m h)) f out) true =
      Pr_fst (kh_dK F) z.1 * f (Some z.1, query_update F j z.1 m h) true.
  { rewrite dletE (psum_finseq (r := [:: z.1])).
    - by [].
    - move=> k; rewrite !inE => hn'.
      case he : (k == z.1) => //.
      by move: hn'; rewrite dlet_unit_ext (hf0 k (negbT he)) mulr0 eqxx.
    - rewrite big_seq1 dlet_unit_ext ger0_norm //.
      exact: mulr_ge0 (ge0_mu _ _) (ge0_mu _ _). }
  rewrite heq.
  apply: ler_pM; try exact: ge0_mu.
  + exact: hpoint.
  + exact: hv.
- have hf0 : forall k, f (Some k, query_update F j k m h) true <= 0.
  { move=> k.
    have hg : getm (get_heap h (origins_loc F)) (k, m) !=
        Some (direct_slot (idx a)).
    { apply/eqP=> he; apply: hn; by exists (k, m). }
    have hzero := query_potential_gate j k m h a ha hb hg.
    have := hf (Some k, query_update F j k m h).
    by rewrite /= hzero. }
  apply: dlet_support_le (mulr_ge0 heps (exprn_ge0 _ heps)) _ => k _.
  rewrite dlet_unit_ext.
  exact: le_trans (hf0 k) (mulr_ge0 heps (exprn_ge0 _ heps)).
Qed.

End QueryContract.
End itsr_query_potential.
