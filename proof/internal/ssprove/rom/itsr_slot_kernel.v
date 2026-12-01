(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_slot_kernel

    Move completion of full-output slots across a table read. A cache miss
    uses a fresh slot; cache hits do not change the completed distribution. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr_slots itsr_trace oracle itsr completion completed_invariant
  completed_kernel heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace.
#[local] Open Scope package_scope.

Module itsr_slot_kernel.
Section SlotKernel.
Context (F : khf) (js : seq slot).

Definition complete_heap (h : heap) : {distr heap / Axioms.R} :=
  dmargin (fun tape => set_heap h (tape_loc F) tape)
    (itsr_complete_map slot (kh_N F) (kh_dN F) js (get_heap h (tape_loc F))).

Lemma complete_heap_get h (l : Location) : l.1 != (tape_loc F).1 ->
  forall s, s \in dinsupp (complete_heap h) -> get_heap s l = get_heap h l.
Proof.
move=> hl s; rewrite /complete_heap dmarginE.
move=> /dinsupp_dlet [t ht hs].
move: hs; rewrite -in_dinsupp => /in_dunit ->.
by rewrite get_set_heap_neq.
Qed.

Lemma complete_heap_put h (l : Location) (v : l) : l.1 != (tape_loc F).1 ->
  complete_heap (set_heap h l v) =
  dmargin (fun s => set_heap s l v) (complete_heap h).
Proof.
move=> hl; have hl' : (tape_loc F).1 != l.1 by rewrite eq_sym.
rewrite /complete_heap get_set_heap_neq //.
rewrite [RHS]dmarginE dlet_dmargin_ext [LHS]dmarginE.
apply: eq_dlet => t.
by rewrite set_heap_commut.
Qed.

Lemma complete_heap_frame (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 != (tape_loc F).1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  (\dlet_(s <- complete_heap h) completed_run c s) =
  lift_heap complete_heap (completed_run c h).
Proof.
eapply completed_kernel_frame with (L := L).
- move=> s l hl; apply: complete_heap_get; exact: hloc.
- move=> s l v hl; apply: complete_heap_put; exact: hloc.
- exact: vc.
Qed.

Lemma frozen_read_missing s x h y :
  getm (get_heap h (map_loc F)) x = None ->
  getm (get_heap h (tape_loc F)) s = Some y ->
  completed_run (read_value F true s x) h =
  dunit (Some y, set_heap
    (set_heap h (tape_loc F) (get_heap h (tape_loc F)))
    (map_loc F) (setm (get_heap h (map_loc F)) x y)).
Proof.
move=> hm ht.
rewrite /read_value; cbn [completed_run].
rewrite hm /=.
cbn [bind completed_run].
rewrite ht /assertD /=.
cbn [bind completed_run].
have he : setm (get_heap h (tape_loc F)) s y = get_heap h (tape_loc F).
{ apply/eq_fmap => k; rewrite setmE.
  case: (eqVneq k s) => [->|hk]; [exact: esym ht | by []]. }
by rewrite he.
Qed.

Lemma lazy_read_missing (hd : LosslessCode (kh_dN F)) s x h :
  getm (get_heap h (map_loc F)) x = None ->
  completed_run (read_value F false s x) h =
  \dlet_(y <- Pr_fst (kh_dN F))
  dunit (Some y, set_heap
    (set_heap h (tape_loc F) (setm (get_heap h (tape_loc F)) s y))
    (map_loc F) (setm (get_heap h (map_loc F)) x y)).
Proof.
move=> hm; rewrite /read_value; cbn [completed_run].
by rewrite hm /= completed_dist_bind.
Qed.

Lemma complete_heap_fresh_read (hd : LosslessCode (kh_dN F)) s x h :
  uniq js -> s \in js -> s \notin domm (get_heap h (tape_loc F)) ->
  getm (get_heap h (map_loc F)) x = None ->
  (\dlet_(h' <- complete_heap h) completed_run (read_value F true s x) h') =
  lift_heap complete_heap (completed_run (read_value F false s x) h).
Proof.
move=> hu hs ht hm.
rewrite /complete_heap dlet_dmargin_ext.
rewrite (itsr_complete_peel _ _ _ _ _ s hu hs ht) dlet_dlet_ext.
rewrite (lazy_read_missing hd s x h hm) /lift_heap dlet_dlet_ext.
apply: eq_dlet => y.
rewrite dlet_unit_ext /= /complete_heap.
rewrite get_set_heap_neq // get_set_heap_eq.
rewrite dmarginE dlet_dmargin_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // t hts z'.
have hty : getm t s = Some y.
{ apply: (itsr_complete_preserves slot (kh_N F) (kh_dN F) js
    (setm (get_heap h (tape_loc F)) s y) s y t) hts.
  by rewrite setmE eqxx. }
have hm' : getm (get_heap (set_heap h (tape_loc F) t) (map_loc F)) x = None
  by rewrite get_set_heap_neq.
have ht' : getm (get_heap (set_heap h (tape_loc F) t) (tape_loc F)) s = Some y
  by rewrite get_set_heap_eq.
rewrite (set_heap_commut _ (map_loc F) _ (tape_loc F) _) //.
rewrite set_heap_contract.
change (completed_run (read_value F true s x) (set_heap h (tape_loc F) t) z' =
  dunit (Some y, set_heap (set_heap h (tape_loc F) t) (map_loc F)
    (setm (get_heap h (map_loc F)) x y)) z').
rewrite (frozen_read_missing s x _ y hm' ht').
by rewrite get_set_heap_eq set_heap_contract get_set_heap_neq.
Qed.

Lemma read_value_present frozen s x h y :
  getm (get_heap h (map_loc F)) x = Some y ->
  completed_run (read_value F frozen s x) h = dunit (Some y, h).
Proof. move=> hm; by rewrite /read_value /= hm. Qed.

Lemma complete_heap_present_read s x h y :
  getm (get_heap h (map_loc F)) x = Some y ->
  (\dlet_(h' <- complete_heap h) completed_run (read_value F true s x) h') =
  lift_heap complete_heap (completed_run (read_value F false s x) h).
Proof.
move=> hm.
rewrite (read_value_present false s x h y hm)
  /lift_heap dlet_unit_ext /= dmarginE.
apply: distr_ext => z; apply: eq_in_dlet => // h' hh z'.
have hm' : getm (get_heap h' (map_loc F)) x = Some y.
{ rewrite (complete_heap_get h (map_loc F) erefl h' hh); exact hm. }
by rewrite hm'.
Qed.

Lemma complete_heap_read (hd : LosslessCode (kh_dN F)) s x h :
  uniq js ->
  (getm (get_heap h (map_loc F)) x = None ->
    s \in js /\ s \notin domm (get_heap h (tape_loc F))) ->
  (\dlet_(h' <- complete_heap h) completed_run (read_value F true s x) h') =
  lift_heap complete_heap (completed_run (read_value F false s x) h).
Proof.
move=> hu hf; case hm : (getm (get_heap h (map_loc F)) x) => [y|].
- exact: complete_heap_present_read hm.
- have [hs ht] := hf hm; exact: complete_heap_fresh_read.
Qed.

End SlotKernel.

Lemma itsr_kernel_bind_support (K : heap_kernel) {A B : choiceType}
    (c0 c1 : raw_code A) (k0 k1 : A -> raw_code B) h :
  (\dlet_(s <- K h) completed_run c0 s) = lift_heap K (completed_run c1 h) ->
  (forall x s, (Some x,s) \in dinsupp (completed_run c1 h) ->
    (\dlet_(s' <- K s) completed_run (k0 x) s') =
    lift_heap K (completed_run (k1 x) s)) ->
  (\dlet_(s <- K h) completed_run (bind c0 k0) s) =
  lift_heap K (completed_run (bind c1 k1) h).
Proof.
move=> hc hk.
rewrite completed_run_bind.
under eq_dlet do rewrite completed_run_bind.
rewrite -dlet_dlet_ext hc /lift_heap.
do 2 rewrite dlet_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[x|] s] hs z'.
- by rewrite dlet_dmargin_ext /= (hk x s hs).
- by rewrite dlet_dmargin_ext /= dlet_unit_ext dmarginE.
Qed.

End itsr_slot_kernel.
