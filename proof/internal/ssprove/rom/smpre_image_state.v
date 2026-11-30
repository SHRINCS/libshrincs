(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_image_state

    A target at each tweak has one image. Query credit is retained until
    that tweak receives its target; assigning the target consumes exactly
    the earlier query slice, while later fresh queries cost one each. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow hidden_point smpre smpre_cached smpre_shadow smpre_state.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow.
#[local] Open Scope package_scope.

Section ImageState.
Context (T : thf) (C : th_T T -> bool) (q : nat).

Definition has_target (tgts : chMap 'nat (th_T T × th_N T)) (t : th_T T) :=
  has (fun j => if getm tgts j is Some (t0, _) then t0 == t else false) (domm tgts).

Lemma has_targetP tgts t :
  reflect (exists j y, getm tgts j = Some (t, y)) (has_target tgts t).
Proof.
apply: (iffP hasP).
- move=> [j hj].
  case he: (getm tgts j) => [[t0 y]|] //= /eqP ht.
  subst t0; by exists j, y.
- move=> [j [y hj]].
  exists j; first by rewrite mem_domm hj.
  by rewrite /= hj eqxx.
Qed.

Lemma has_target_set tgts j t y s : getm tgts j = None ->
  has_target (setm tgts j (t, y)) s = ((s == t) || has_target tgts s)%B.
Proof.
move=> hj.
apply/idP/idP.
- move/has_targetP => [i [z hi]].
  move: hi; rewrite setmE.
  case: eqP => [_ [<- _]|hn hi].
  + by rewrite eqxx.
  + apply/orP; right; apply/has_targetP; by exists i, z.
- move=> /orP [/eqP ->|/has_targetP [i [z hi]]].
  + apply/has_targetP; exists j, y; by rewrite setmE eqxx.
  + apply/has_targetP; exists i, z.
    rewrite setmE.
    case: eqP => // he.
    by subst i; rewrite hj in hi.
Qed.

Definition image_pending (outs : seq (th_T T × th_N T))
    (tgts : chMap 'nat (th_T T × th_N T)) :=
  count (fun ty => ~~ has_target tgts ty.1) outs.

Lemma image_pending_le outs tgts : (image_pending outs tgts <= size outs)%nat.
Proof. exact: count_size. Qed.

Lemma image_pending_target outs tgts j t y :
  getm tgts j = None -> ~~ has_target tgts t ->
  (image_pending outs (setm tgts j (t, y)) + count (fun ty => ty.1 == t) outs =
   image_pending outs tgts)%nat.
Proof.
move=> hj ht.
elim: outs => [|[s z] outs ih] //=.
rewrite /image_pending /= (has_target_set _ _ _ _ _ hj).
case he: (s == t).
- move/eqP: he => ->.
  by rewrite (negbTE ht) /= add0n add1n addnS -/image_pending ih.
- rewrite /= add0n -/image_pending.
  by rewrite -addnA -/image_pending ih.
Qed.

Definition image_reserved (h : heap) :=
  forall j t y, getm (get_heap h (targets_loc T)) j = Some (t, y) ->
  [/\ (j < size (get_heap h (ud_tws_loc T)))%nat,
      t \in get_heap h (ud_tws_loc T) & C t].

Definition image_unique (h : heap) :=
  forall i j t y z,
    getm (get_heap h (targets_loc T)) i = Some (t, y) ->
    getm (get_heap h (targets_loc T)) j = Some (t, z) -> i = j.

Definition image_table (h : heap) :=
  forall x y, C x.1.2 -> getm (get_heap h (map_loc T)) x = Some y ->
    (x.1.2, y) \in get_heap h (outputs_loc T).

Definition image_clean (h : heap) :=
  get_heap h image_loc = false ->
  forall j t y, getm (get_heap h (targets_loc T)) j = Some (t, y) ->
    (t, y) \notin get_heap h (outputs_loc T).

Definition smpre_image_inv (h : heap) :=
  [/\ image_reserved h, image_unique h, image_table h, image_clean h &
      (get_heap h count_loc <= q)%nat].

Definition image_potential (N : nat) (h : heap) : Axioms.R :=
  ((q - get_heap h count_loc +
    image_pending (get_heap h (outputs_loc T)) (get_heap h (targets_loc T)))%nat)%:R / N%:R.

Lemma image_fresh_index h : image_reserved h ->
  getm (get_heap h (targets_loc T)) (size (get_heap h (ud_tws_loc T))) = None.
Proof.
move=> hr.
case he: (getm _ _) => [[t y]|] //.
have [hj _ _] := hr _ t y he.
by rewrite ltnn in hj.
Qed.

Lemma image_fresh_tweak h t : image_reserved h ->
  t \notin get_heap h (ud_tws_loc T) -> ~~ has_target (get_heap h (targets_loc T)) t.
Proof.
move=> hr ht.
apply/negP => /has_targetP [j [y hj]].
have [_ ht' _] := hr j t y hj.
by rewrite ht' in ht.
Qed.

Lemma image_target_value h j t y z : image_unique h ->
  getm (get_heap h (targets_loc T)) j = Some (t, y) ->
  image_hit T (get_heap h (targets_loc T)) t z = (z == y).
Proof.
move=> hu hj.
apply/idP/idP.
- move/hasP => [i hi /eqP he].
  have hi_eq := hu i j t z y he hj.
  subst i.
  rewrite hj in he.
  by case: he => ->.
- move/eqP => ->.
  exact: smpre_image_hit hj.
Qed.

Lemma image_no_target tgts t y : ~~ has_target tgts t -> ~~ image_hit T tgts t y.
Proof.
move=> ht.
apply/negP => /hasP [j hj /eqP he].
move/negP: ht; apply.
apply/has_targetP; by exists j, y.
Qed.


Lemma image_inv_put h (l : Location) (v : l) :
  l.1 != (ud_tws_loc T).1 -> l.1 != (targets_loc T).1 ->
  l.1 != (map_loc T).1 -> l.1 != (outputs_loc T).1 ->
  l.1 != image_loc.1 -> l.1 != count_loc.1 ->
  smpre_image_inv h -> smpre_image_inv (set_heap h l v).
Proof.
move=> ht hg hm ho hb hc.
by rewrite /smpre_image_inv /image_reserved /image_unique /image_table /image_clean
  !get_set_heap_neq // eq_sym.
Qed.

Lemma image_inv_reserve h t : smpre_image_inv h ->
  smpre_image_inv (set_heap h (ud_tws_loc T) (rcons (get_heap h (ud_tws_loc T)) t)).
Proof.
move=> [hr hu hm hb hc].
rewrite /smpre_image_inv /image_reserved /image_unique /image_table /image_clean
  get_set_heap_eq !get_set_heap_neq //.
split => // j s y hj.
have [hi hs hcs] := hr j s y hj.
rewrite size_rcons mem_rcons in_cons hs orbT.
split => //; exact: leq_trans hi (leqnSn _).
Qed.

Lemma image_inv_charge h : smpre_image_inv h -> (get_heap h count_loc < q)%nat ->
  smpre_image_inv (set_heap h count_loc (get_heap h count_loc).+1).
Proof.
move=> [hr hu hm hb hc] hcap.
by rewrite /smpre_image_inv /image_reserved /image_unique /image_table /image_clean
  get_set_heap_eq !get_set_heap_neq //; split.
Qed.

Lemma image_inv_cache h j t y : smpre_image_inv h ->
  getm (get_heap h (targets_loc T)) j = None ->
  ~~ has_target (get_heap h (targets_loc T)) t ->
  (j < size (get_heap h (ud_tws_loc T)))%nat ->
  t \in get_heap h (ud_tws_loc T) -> C t ->
  smpre_image_inv (smpre_cache_heap T h j t y).
Proof.
move=> [hr hu hm hb hc] hj ht hidx htw hct.
rewrite /smpre_image_inv /image_reserved /image_unique /image_table /image_clean
  /smpre_cache_heap get_set_heap_eq !(get_set_heap_neq _ image_loc) //
  get_set_heap_eq !(get_set_heap_neq _ (targets_loc T)) //.
split => //.
- move=> i s z; rewrite setmE.
  case: eqP => [-> [<- _]|_ he]; first by split.
  exact: hr he.
- move=> i k s z w; rewrite !setmE.
  case: eqP => [-> [<- _]|hi he].
  + case: eqP => // hk he.
    exfalso; move/negP: ht; apply.
    apply/has_targetP; by exists k, w.
  + case: eqP => [-> [hs hw]|hk hkmap].
    * exfalso; move/negP: ht; apply.
      apply/has_targetP; exists i, z; by rewrite hs.
    * exact: hu he hkmap.
- move=> hflag i s z.
  have hf : get_heap h image_loc = false.
  { by move: hflag; case: (get_heap h image_loc). }
  have hn : (t, y) \notin get_heap h (outputs_loc T).
  { by move: hflag; rewrite hf /= => ->. }
  rewrite setmE.
  case: eqP => [_ [<- <-]|_ he]; first exact: hn.
  exact: hb hf i s z he.
Qed.


Lemma image_inv_record h x y : smpre_image_inv h ->
  smpre_image_inv (smpre_record_heap T C h x y).
Proof.
move=> [hr hu hm hb hc].
rewrite /smpre_record_heap.
case hcx: (C x.1.2); last by split.
rewrite /smpre_image_inv /image_reserved /image_unique /image_table /image_clean
  get_set_heap_eq !(get_set_heap_neq _ image_loc) //
  get_set_heap_eq !(get_set_heap_neq _ (outputs_loc T)) //.
split => //.
- move=> a z hca he; rewrite in_cons (hm a z hca he) orbT; by [].
- move=> hf j t z hj.
  have hf0 : get_heap h image_loc = false.
  { by move: hf; case: (get_heap h image_loc). }
  have hh : image_hit T (get_heap h (targets_loc T)) x.1.2 y = false.
  { by move: hf; rewrite hf0. }
  rewrite in_cons negb_or (hb hf0 j t z hj) andbT.
  apply/negP => /eqP he.
  have hh1 := smpre_image_hit T _ j t z hj.
  by case: he => ht hz; rewrite ht hz hh in hh1.
Qed.

Lemma image_inv_map h x y : smpre_image_inv h ->
  (C x.1.2 -> (x.1.2, y) \in get_heap h (outputs_loc T)) ->
  smpre_image_inv (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)).
Proof.
move=> [hr hu hm hb hc] hy.
rewrite /smpre_image_inv /image_reserved /image_unique /image_table /image_clean
  get_set_heap_eq !(get_set_heap_neq _ (map_loc T)) //.
split => // a z ha; rewrite setmE.
case: eqP => [he [<-]|_ he].
- subst a; exact: hy ha.
- exact: hm ha he.
Qed.

Lemma image_record_map h x y :
  smpre_record_heap T C (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y =
  set_heap (smpre_record_heap T C h x y) (map_loc T)
    (setm (get_heap h (map_loc T)) x y).
Proof.
rewrite /smpre_record_heap.
case: (C x.1.2) => //.
rewrite !get_set_heap_neq //.
by rewrite (set_heap_commut _ (map_loc T) _) // (set_heap_commut _ (map_loc T) _).
Qed.

Lemma image_inv_fresh h x y : smpre_image_inv h ->
  smpre_image_inv (smpre_record_heap T C
    (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y).
Proof.
move=> hi; rewrite image_record_map.
have hm : get_heap (smpre_record_heap T C h x y) (map_loc T) = get_heap h (map_loc T).
{ rewrite /smpre_record_heap; case: (C x.1.2) => //.
  by rewrite !get_set_heap_neq. }
rewrite -hm.
apply: image_inv_map; first exact: image_inv_record hi.
move=> hx; rewrite /smpre_record_heap hx.
by rewrite get_set_heap_neq // get_set_heap_eq in_cons eqxx.
Qed.

Lemma image_cached_clean h x y : smpre_image_inv h ->
  get_heap h image_loc = false ->
  getm (get_heap h (map_loc T)) x = Some y ->
  get_heap (smpre_record_heap T C h x y) image_loc = false.
Proof.
move=> [hr hu hm hb hc] hf he.
rewrite /smpre_record_heap.
case hx: (C x.1.2) => //.
rewrite get_set_heap_eq hf /=.
apply/negbTE/negP => /hasP [j hj /eqP ht].
have hn := hb hf j x.1.2 y ht.
by rewrite (hm x y hx he) in hn.
Qed.

Lemma image_cache_clean h j t y : get_heap h image_loc = false ->
  y \notin hidden_query_slice (th_T T) (th_N T) (get_heap h (outputs_loc T)) t ->
  get_heap (smpre_cache_heap T h j t y) image_loc = false.
Proof.
move=> hf hy; rewrite /smpre_cache_heap get_set_heap_eq hf /=.
apply/negbTE/negP => ht.
move/negP: hy; apply.
rewrite /hidden_query_slice in_fset.
apply/mapP; exists (t, y) => //.
by rewrite mem_filter eqxx ht.
Qed.

End ImageState.
