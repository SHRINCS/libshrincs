(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_bound

    A fresh uniform key hits a fixed HASH transcript with probability at
    most its length divided by the key-space size. Deferring the ideal
    key makes this count valid for arbitrary adaptive adversaries. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange fill_avoid.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_state prf_invariant prf_adaptive prf_numeric prf_redraw
  smud_shadow smud_bound smud_invariant completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Bound.
Context (F : khf).

Definition prf_initial (key : kh_K F) : heap :=
  set_heap (set_heap empty_heap (prf_k_loc F) (Some key)) (map_loc F) emptym.

Lemma prf_initial_key key : get_heap (prf_initial key) (prf_k_loc F) = Some key.
Proof. by rewrite /prf_initial get_set_heap_neq // get_set_heap_eq. Qed.

Lemma prf_initial_inv key : prf_inv F key (prf_initial key).
Proof.
by rewrite /prf_inv prf_initial_key /prf_initial get_set_heap_eq !get_set_heap_neq.
Qed.

Lemma prf_initial_numeric key q : prf_numeric_inv F key q (prf_initial key).
Proof.
split; first exact: prf_initial_inv.
by rewrite /prf_numeric /prf_initial !get_set_heap_neq.
Qed.

Lemma prf_initial_overlay key : prf_overlay F key (prf_initial key) = prf_initial key.
Proof.
rewrite /prf_overlay /prf_plants /prf_initial get_set_heap_eq.
rewrite !(get_set_heap_neq _ _ _ (plants_loc F)) // get_empty_heap /=.
by rewrite set_heap_contract.
Qed.

Lemma prf_initial_redraw key :
  prf_redraw F (prf_initial key) = dmargin prf_initial (Pr_fst (kh_dK F)).
Proof.
rewrite /prf_redraw !dmarginE.
apply: eq_dlet => k.
congr (dunit _).
rewrite /prf_initial set_heap_commut //.
by rewrite set_heap_contract.
Qed.

Definition prf_hit (h : heap) : bool :=
  if get_heap h (prf_k_loc F) is Some k then prf_bad F k h else false.

Lemma prf_ideal_hit key p q (L : Locations)
    (sepL : fseparate L (locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) :
  dmargin (bad_pair (prf_bad F key))
    (completed_run (code_link c (prf_shadow_game F p q false)) (prf_initial key)) =
  dmargin (bad_pair prf_hit)
    (completed_run (code_link c (prf_shadow_game F p q false)) (prf_initial key)).
Proof.
rewrite !dmarginE.
apply: distr_ext => z.
apply: eq_in_dlet => // out hout z'.
have [[hk _] _] := prf_numeric_adaptive F key q L p sepL c vc
  (prf_initial key) (prf_initial_numeric key q) out hout.
by rewrite /bad_pair /prf_hit hk.
Qed.

Context (N : nat) (hpos : (0 < N)%nat)
  (enc : 'I_N -> kh_K F) (henc : injective enc)
  (huniform : Pr_fst (kh_dK F) = dmargin enc (uniform N).π2).

Lemma prf_key_hit_le (qs : seq (kh_K F)) :
  dmargin (fun k => k \in qs) (Pr_fst (kh_dK F)) true <= (size qs)%:R / N%:R.
Proof.
have hg k : k \notin fset qs ->
    `|dunit (k \in qs) true - dunit false true| <= (0 : Axioms.R).
{ move=> hk. by rewrite in_fset in hk; rewrite (negbTE hk) subrr normr0. }
have hb := finite_sample_split_le N hpos (kh_K F) (kh_dK F) enc henc huniform
  (fset qs) 0 true (fun k => dunit (k \in qs)) (fun _ => dunit false) (lexx _) hg.
have hz : (\dlet_(_ <- Pr_fst (kh_dK F)) dunit false) true = 0.
{ apply: dlet_at0 => k. by rewrite dunit1E. }
rewrite hz subr0 addr0 in hb.
rewrite dmarginE.
apply: le_trans (ler_norm _) _.
apply: le_trans hb _.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
exact: size_fset.
Qed.

Lemma prf_redraw_hit_le h :
  dmargin prf_hit (prf_redraw F h) true <=
  (size (get_heap h (queries_loc F)))%:R / N%:R.
Proof.
have he : dmargin prf_hit (prf_redraw F h) =
    dmargin (fun k => k \in get_heap h (queries_loc F)) (Pr_fst (kh_dK F)).
{ rewrite /prf_redraw [LHS]dmarginE dlet_dmargin_ext [RHS]dmarginE.
  apply: eq_dlet => k.
  by rewrite /prf_hit get_set_heap_eq /prf_bad get_set_heap_neq. }
rewrite he.
exact: prf_key_hit_le.
Qed.

Lemma prf_bad_le p q (L : Locations)
    (sepL : fseparate L (locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) :
  (\dlet_(key <- Pr_fst (kh_dK F))
    dmargin (bad_pair (prf_bad F key))
      (completed_run (code_link c (prf_shadow_game F p q false)) (prf_initial key))) true
  <= q%:R / N%:R.
Proof.
pose key0 := enc (Ordinal hpos).
under eq_dlet do rewrite (prf_ideal_hit _ p q L sepL c vc).
rewrite -dmargin_dlet_ext.
have hd := prf_redraw_adaptive F key0 p q L sepL c vc
  (prf_initial key0) (prf_initial_inv key0).
rewrite prf_initial_redraw dlet_dmargin_ext in hd.
rewrite hd.
have he : dmargin (bad_pair prf_hit)
    (lift_heap (prf_redraw F)
      (completed_run (code_link c (prf_shadow_game F p q false)) (prf_initial key0))) true =
    (\dlet_(out <- completed_run (code_link c (prf_shadow_game F p q false))
        (prf_initial key0)) dmargin prf_hit (prf_redraw F out.2)) true.
{ rewrite -lift_heap_bad pr_pred1 pr_dmargin.
  apply: eq_pr => out.
  change ((bad_pair prf_hit out == true) = bad_pair prf_hit out).
  by case: (bad_pair prf_hit out). }
rewrite he.
apply: dlet_support_le; first by rewrite divr_ge0 ?ler0n.
move=> out hout.
have [_ [hcnt hq]] := prf_numeric_adaptive F key0 q L p sepL c vc
  (prf_initial key0) (prf_initial_numeric key0 q) out hout.
apply: le_trans (prf_redraw_hit_le out.2) _.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
exact: leq_trans hcnt hq.
Qed.

End Bound.
