(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_image_query

    A new independent target spends exactly the earlier class-output
    slice at its fresh tweak. Its hidden input and seed remain framed. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_invariant completion completed_invariant
  hidden_point smpre smpre_cached smpre_shadow smpre_state smpre_image_state
  smpre_image_potential smpre_image_rule.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Query.
Context (T : thf) (C : th_T T -> bool) (q N : nat)
  (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T))
  (hPP : LosslessCode (th_dPP T)) (hpos : (0 < N)%nat)
  (enc : 'I_N -> th_N T) (henc : injective enc)
  (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).
Local Abbreviation pot := (image_potential T q N).
Local Abbreviation inv := (smpre_image_inv T C q).

Lemma image_target_draw h j t pp x
    (F : option (th_N T) * heap -> {distr bool / Axioms.R}) :
  inv h -> get_heap h image_loc = false ->
  getm (get_heap h (targets_loc T)) j = None ->
  ~~ has_target T (get_heap h (targets_loc T)) t ->
  (j < size (get_heap h (ud_tws_loc T)))%nat ->
  t \in get_heap h (ud_tws_loc T) -> C t -> image_cont T C q N F ->
  (\dlet_(out <- completed_run
    (y ← th_dN T ;;
     ps ← get (smud_shadow.plants_loc T) ;;
     #put (smud_shadow.plants_loc T) := (((pp, t), x), y) :: ps ;;
     smpre_cache T j t y) h) F out) true <= pot h.
Proof.
move=> hi hf hj ht hidx htw hct hF.
rewrite completed_dist_bind // dlet_dlet_ext.
set y0 := enc (Ordinal hpos).
set r := pot (smpre_cache_heap T h j t y0).
have hr : 0 <= r by exact: image_potential_ge0.
apply: le_trans (image_finite_sample_le T N hpos enc henc hu
  (hidden_query_slice (th_T T) (th_N T) (get_heap h (outputs_loc T)) t) r _ hr _) _.
- move=> y hy.
  cbn [bind completed_run].
  rewrite smpre_cache_run dlet_unit_ext.
  set s := set_heap h (smud_shadow.plants_loc T)
    ((((pp, t), x), y) :: get_heap h (smud_shadow.plants_loc T)).
  have hs : inv s by apply: image_inv_put => //.
  have hsidx : getm (get_heap s (targets_loc T)) j = None.
  { by rewrite /s get_set_heap_neq. }
  have hst : ~~ has_target T (get_heap s (targets_loc T)) t.
  { by rewrite /s get_set_heap_neq. }
  have hsi : (j < size (get_heap s (ud_tws_loc T)))%nat.
  { by rewrite /s get_set_heap_neq. }
  have hstw : t \in get_heap s (ud_tws_loc T).
  { by rewrite /s get_set_heap_neq. }
  have his : inv (smpre_cache_heap T s j t y).
  { exact: image_inv_cache hs hsidx hst hsi hstw hct. }
  have hfs : get_heap (smpre_cache_heap T s j t y) image_loc = false.
  { apply: image_cache_clean.
    - by rewrite /s get_set_heap_neq.
    - by rewrite /s get_set_heap_neq. }
  have hp : pot (smpre_cache_heap T s j t y) = r.
  { rewrite /r -(image_cache_potential_same T q N h j t y y0).
    rewrite /image_potential /smpre_cache_heap
      !(get_set_heap_neq _ image_loc) // !get_set_heap_eq
      !(get_set_heap_neq _ (targets_loc T)) //.
    by rewrite /s !get_set_heap_neq. }
  rewrite -hp; exact: hF (Some y, smpre_cache_heap T s j t y) his hfs.
- rewrite -(image_cache_potential T q N h j t y0 hj ht) addrC lerD2l.
  apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
  rewrite ler_nat; exact: hidden_query_slice_size.
Qed.

Lemma image_target_tail h j t pp
    (F : option (th_N T) * heap -> {distr bool / Axioms.R}) :
  inv h -> get_heap h image_loc = false ->
  getm (get_heap h (targets_loc T)) j = None ->
  ~~ has_target T (get_heap h (targets_loc T)) t ->
  (j < size (get_heap h (ud_tws_loc T)))%nat ->
  t \in get_heap h (ud_tws_loc T) -> C t -> image_cont T C q N F ->
  (\dlet_(out <- completed_run
    (x ← th_dM T ;; y ← th_dN T ;;
     ps ← get (smud_shadow.plants_loc T) ;;
     #put (smud_shadow.plants_loc T) := (((pp, t), x), y) :: ps ;;
     smpre_cache T j t y) h) F out) true <= pot h.
Proof.
move=> hi hf hj ht hidx htw hct hF.
rewrite completed_dist_bind // dlet_dlet_ext.
apply: dlet_support_le; first exact: image_potential_ge0.
move=> x hx; exact: image_target_draw hi hf hj ht hidx htw hct hF.
Qed.


Lemma image_target_seed h j t
    (F : option (th_N T) * heap -> {distr bool / Axioms.R}) :
  inv h -> get_heap h image_loc = false ->
  getm (get_heap h (targets_loc T)) j = None ->
  ~~ has_target T (get_heap h (targets_loc T)) t ->
  (j < size (get_heap h (ud_tws_loc T)))%nat ->
  t \in get_heap h (ud_tws_loc T) -> C t -> image_cont T C q N F ->
  (\dlet_(out <- completed_run
    (pp ← get_pp T ;; x ← th_dM T ;; y ← th_dN T ;;
     ps ← get (smud_shadow.plants_loc T) ;;
     #put (smud_shadow.plants_loc T) := (((pp, t), x), y) :: ps ;;
     smpre_cache T j t y) h) F out) true <= pot h.
Proof.
move=> hi hf hj ht hidx htw hct hF.
rewrite /get_pp; cbn [bind completed_run].
case: (get_heap h (ud_pp_loc T)) => [pp|].
- exact: image_target_tail hi hf hj ht hidx htw hct hF.
- rewrite bind_assoc completed_dist_bind // dlet_dlet_ext.
  apply: dlet_support_le; first exact: image_potential_ge0.
  move=> pp hp; cbn [bind completed_run].
  rewrite -(image_potential_put T q N h (ud_pp_loc T) (Some pp)) //.
  apply: image_target_tail => //.
  + by apply: image_inv_put.
  + by rewrite get_set_heap_neq.
  + by rewrite get_set_heap_neq.
  + by rewrite get_set_heap_neq.
  + by rewrite get_set_heap_neq.
  + by rewrite get_set_heap_neq.
Qed.

Lemma image_query_rule p t : image_rule T C q N (query_body T C p false t).
Proof.
move=> h hi hf F hF.
rewrite /query_body /smud_shadow.query_body.
cbn [bind completed_run].
case hc: (C t); last first.
{ rewrite assertD_false completed_bind_fail dlet_unit_ext.
  exact: hF (None, h) hi hf. }
rewrite assertD_true; cbn [bind completed_run].
case: (~~ get_heap h ud_rev_loc); last first.
{ rewrite assertD_false completed_bind_fail dlet_unit_ext.
  exact: hF (None, h) hi hf. }
rewrite assertD_true; cbn [bind completed_run].
case: (size (get_heap h (ud_tws_loc T)) < p)%nat; last first.
{ rewrite assertD_false completed_bind_fail dlet_unit_ext.
  exact: hF (None, h) hi hf. }
rewrite assertD_true.
case ht: (t \notin get_heap h (ud_tws_loc T)); last first.
{ rewrite assertD_false completed_bind_fail dlet_unit_ext.
  exact: hF (None, h) hi hf. }
rewrite assertD_true; cbn [bind completed_run].
repeat setoid_rewrite bind_assoc.
cbn [bind].
set s := set_heap h (ud_tws_loc T) (rcons (get_heap h (ud_tws_loc T)) t).
have [hr _ _ _ _] := hi.
rewrite -(image_potential_put T q N h (ud_tws_loc T)
  (rcons (get_heap h (ud_tws_loc T)) t)) // -/s.
apply: image_target_seed => //.
- exact: image_inv_reserve hi.
- by rewrite /s get_set_heap_neq.
- rewrite /s get_set_heap_neq //; exact: image_fresh_index hr.
- rewrite /s get_set_heap_neq //; exact: image_fresh_tweak hr ht.
- by rewrite /s get_set_heap_eq size_rcons.
- by rewrite /s get_set_heap_eq mem_rcons in_cons eqxx.
Qed.

End Query.
