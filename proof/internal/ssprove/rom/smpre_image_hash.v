(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_image_hash

    A fresh class hash after target assignment has at most one forbidden
    output. Before assignment it retains one unit of pending credit. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_invariant completion completed_invariant
  smpre smpre_cached smpre_shadow smpre_state smpre_image_state smpre_image_potential smpre_image_rule.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Hash.
Context (T : thf) (C : th_T T -> bool) (q N : nat)
  (hN : LosslessCode (th_dN T)) (hpos : (0 < N)%nat)
  (enc : 'I_N -> th_N T) (henc : injective enc)
  (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).
Local Abbreviation pot := (image_potential T q N).
Local Abbreviation inv := (smpre_image_inv T C q).
Local Abbreviation credit := (image_record_credit T C q N).

Lemma image_read_record_bound h x
    (F : option (th_N T) * heap -> {distr bool / Axioms.R}) :
  inv h -> get_heap h image_loc = false -> image_cont T C q N F ->
  (\dlet_(out <- completed_run (y ← read_hash T x ;; record T C x y) h) F out) true <=
    (if (C x.1.2 && has_target T (get_heap h (targets_loc T)) x.1.2)%B
      then 1 / N%:R else 0) + credit h x.
Proof.
move=> hi hf hF.
have hnonneg : 0 <= credit h x by exact: image_record_credit_ge0.
have hcharge : credit h x <=
    (if (C x.1.2 && has_target T (get_heap h (targets_loc T)) x.1.2)%B
      then 1 / N%:R else 0) + credit h x.
{ rewrite lerDr; case: (_ && _)%B => //.
  by rewrite divr_ge0 // ler0n. }
rewrite /read_hash /rom_read.
cbn [bind completed_run].
case hm: (getm (get_heap h (map_loc T)) x) => [y|].
- rewrite smpre_record_run dlet_unit_ext.
  apply: le_trans _ hcharge.
  rewrite -(image_record_creditE T C q N h x y).
  apply: hF; first exact: image_inv_record hi.
  exact: image_cached_clean hi hf hm.
- rewrite bind_assoc completed_dist_bind // dlet_dlet_ext.
  have he y : (\dlet_(out <- completed_run
      (#put (map_loc T) := setm (get_heap h (map_loc T)) x y ;; record T C x y) h)
      F out) = F (Some y, smpre_record_heap T C
        (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y).
  { by rewrite /= smpre_record_run dlet_unit_ext. }
  under eq_dlet do rewrite he.
  have hgood y : (C x.1.2 -> ~~ image_hit T (get_heap h (targets_loc T)) x.1.2 y) ->
    F (Some y, smpre_record_heap T C
        (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y) true <= credit h x.
  { move=> hy.
    have hp : pot (smpre_record_heap T C
        (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y) = credit h x.
    { by rewrite image_record_creditE image_record_credit_put. }
    rewrite -hp.
    apply: hF; first exact: image_inv_fresh hi.
    rewrite /smpre_record_heap.
    case hx: (C x.1.2).
    - by rewrite get_set_heap_eq !get_set_heap_neq // hf (negbTE (hy hx)).
    - by rewrite get_set_heap_neq. }
  case hx: (C x.1.2) => /=; last first.
  { rewrite add0r; apply: dlet_support_le => // y hy.
    apply: hgood; by rewrite hx. }
  case ht: (has_target T (get_heap h (targets_loc T)) x.1.2) => /=; last first.
  { rewrite add0r; apply: dlet_support_le => // y hy.
    move=> /=; apply: hgood => _.
    apply: image_no_target; by rewrite ht. }
  move/has_targetP: ht => [j [z hj]].
  have [hr huniq htab hclean hcount] := hi.
  apply: le_trans (image_finite_sample_le T N hpos enc henc hu
    [fset z] (credit h x) _ hnonneg _) _.
  + move=> y hy; apply: hgood => _.
    rewrite (image_target_value T h j x.1.2 z y huniq hj).
    by move: hy; rewrite in_fset !inE.
  + rewrite lerD2r; apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
    change (((size [fset z])%:R : Axioms.R) <= (1%nat)%:R).
    rewrite ler_nat; exact: size_fset.
Qed.

Lemma image_hash_rule : forall x, image_rule T C q N (hash_body T C q x).
Proof.
move=> x h hi hf F hF.
rewrite /hash_body /smud_shadow.hash_body /rom_charge.
cbn [bind completed_run].
case hcap: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail dlet_unit_ext.
  exact: hF (None, h) hi hf. }
rewrite assertD_true.
cbn [bind completed_run].
set s := set_heap h count_loc (get_heap h count_loc).+1.
set u := set_heap s (smud_shadow.queries_loc T)
  (if C x.1.2 then smud_shadow.project_input T x :: get_heap s (smud_shadow.queries_loc T)
   else get_heap s (smud_shadow.queries_loc T)).
have hs : inv s by exact: image_inv_charge hi hcap.
have hiu : inv u by apply: image_inv_put => //.
have hfu : get_heap u image_loc = false.
{ by rewrite /u /s !get_set_heap_neq. }
have hb := image_read_record_bound u x F hiu hfu hF.
apply: le_trans hb _.
rewrite /u image_record_credit_put // get_set_heap_neq //.
rewrite /s /image_record_credit get_set_heap_eq !get_set_heap_neq //.
change ((if (C x.1.2 && has_target T (get_heap h (targets_loc T)) x.1.2)%B
  then 1 / N%:R else 0) + image_after_hash T C q N h x <= pot h).
case ht: (has_target T (get_heap h (targets_loc T)) x.1.2).
- case hx: (C x.1.2) => /=.
  + by rewrite image_after_hash_target // ht.
  + rewrite add0r; exact: image_after_hash_le.
- rewrite andbF add0r; exact: image_after_hash_le.
Qed.

End Hash.
