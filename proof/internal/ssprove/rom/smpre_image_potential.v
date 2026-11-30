(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_image_potential

    The image-collision allowance is the remaining shared budget plus
    earlier class outputs whose tweak has not received a target. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow hidden_point smpre smpre_cached smpre_shadow smpre_state smpre_image_state.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Potential.
Context (T : thf) (C : th_T T -> bool) (q N : nat).
Local Abbreviation pot := (image_potential T q N).

Lemma image_potential_ge0 h : 0 <= pot h.
Proof. by rewrite /image_potential divr_ge0 ?ler0n. Qed.

Lemma image_potential_put h (l : Location) (v : l) :
  l.1 != count_loc.1 -> l.1 != (outputs_loc T).1 -> l.1 != (targets_loc T).1 ->
  pot (set_heap h l v) = pot h.
Proof.
move=> hc ho ht.
by rewrite /image_potential !get_set_heap_neq // eq_sym.
Qed.

Lemma image_cache_potential h j t y :
  getm (get_heap h (targets_loc T)) j = None ->
  ~~ has_target T (get_heap h (targets_loc T)) t ->
  pot (smpre_cache_heap T h j t y) +
    (count (fun ty => ty.1 == t) (get_heap h (outputs_loc T)))%:R / N%:R = pot h.
Proof.
move=> hj ht.
rewrite /image_potential /smpre_cache_heap
  !(get_set_heap_neq _ image_loc) // get_set_heap_eq
  !(get_set_heap_neq _ (targets_loc T)) //.
rewrite -mulrDl -natrD -addnA (image_pending_target T _ _ _ _ _ hj ht).
by [].
Qed.

Lemma image_cache_potential_same h j t y z :
  pot (smpre_cache_heap T h j t y) = pot (smpre_cache_heap T h j t z).
Proof.
rewrite /image_potential /smpre_cache_heap
  !(get_set_heap_neq _ image_loc) // !get_set_heap_eq
  !(get_set_heap_neq _ (targets_loc T)) //.
congr (_ / _); congr (_%:R); congr (_ + _)%nat.
rewrite /image_pending; apply: eq_count => -[s w] /=.
congr (~~ _); apply/has_targetP/has_targetP; move=> [i [v hi]].
- exists i; move: hi; rewrite !setmE.
  case: eqP => [_ [hs hv]|hn hi].
  + exists z; by rewrite hs.
  + by exists v.
- exists i; move: hi; rewrite !setmE.
  case: eqP => [_ [hs hv]|hn hi].
  + exists y; by rewrite hs.
  + by exists v.
Qed.

Definition image_after_hash (h : heap) (x : hash_input T) : Axioms.R :=
  ((q - (get_heap h count_loc).+1 +
    (~~ has_target T (get_heap h (targets_loc T)) x.1.2 && C x.1.2)%B +
    image_pending T (get_heap h (outputs_loc T)) (get_heap h (targets_loc T)))%nat)%:R / N%:R.

Lemma image_after_hash_ge0 h x : 0 <= image_after_hash h x.
Proof. by rewrite /image_after_hash divr_ge0 ?ler0n. Qed.

Lemma image_record_potential h x y :
  pot (smpre_record_heap T C (set_heap h count_loc (get_heap h count_loc).+1) x y) =
  image_after_hash h x.
Proof.
rewrite /image_potential /smpre_record_heap /image_after_hash.
case hc: (C x.1.2).
- rewrite !(get_set_heap_neq _ image_loc) // get_set_heap_eq
    !(get_set_heap_neq _ (outputs_loc T)) //
    get_set_heap_eq !(get_set_heap_neq _ count_loc) //.
  by rewrite /image_pending /= andbT addnA.
- rewrite get_set_heap_eq !(get_set_heap_neq _ count_loc) //.
  by rewrite andbF addn0.
Qed.

Lemma image_after_hash_le h x : (get_heap h count_loc < q)%nat ->
  image_after_hash h x <= pot h.
Proof.
move=> hc; rewrite /image_after_hash /image_potential.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
apply: leq_add => //.
apply: leq_trans (leq_add (leqnn _) (leq_b1 _)) _.
by rewrite addn1 (subnSK hc).
Qed.

Lemma image_after_hash_target h x : (get_heap h count_loc < q)%nat ->
  has_target T (get_heap h (targets_loc T)) x.1.2 ->
  1 / N%:R + image_after_hash h x = pot h.
Proof.
move=> hc ht; rewrite /image_after_hash /image_potential ht /= addn0.
rewrite -mulrDl addrC natr1 -addSn (subnSK hc).
by [].
Qed.


Definition image_record_credit (h : heap) (x : hash_input T) : Axioms.R :=
  ((q - get_heap h count_loc +
    (~~ has_target T (get_heap h (targets_loc T)) x.1.2 && C x.1.2)%B +
    image_pending T (get_heap h (outputs_loc T)) (get_heap h (targets_loc T)))%nat)%:R / N%:R.

Lemma image_record_credit_ge0 h x : 0 <= image_record_credit h x.
Proof. by rewrite /image_record_credit divr_ge0 ?ler0n. Qed.

Lemma image_record_creditE h x y :
  pot (smpre_record_heap T C h x y) = image_record_credit h x.
Proof.
rewrite /image_potential /smpre_record_heap /image_record_credit.
case hc: (C x.1.2) => /=.
- rewrite !(get_set_heap_neq _ image_loc) // get_set_heap_eq
    !(get_set_heap_neq _ (outputs_loc T)) //.
  by rewrite /image_pending /= andbT addnA.
- by rewrite andbF addn0.
Qed.

Lemma image_record_credit_put h (l : Location) (v : l) x :
  l.1 != count_loc.1 -> l.1 != (outputs_loc T).1 -> l.1 != (targets_loc T).1 ->
  image_record_credit (set_heap h l v) x = image_record_credit h x.
Proof.
move=> hc ho ht.
by rewrite /image_record_credit !get_set_heap_neq // eq_sym.
Qed.

End Potential.
