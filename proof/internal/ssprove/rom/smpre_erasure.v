(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_erasure

    Erase hidden-input and image-hit instrumentation from SM-PRE.
    The proof-side target cache and all guards are preserved. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smpre smpre_cached smpre_shadow smpre_state smpre_adaptive
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smud_shadow smpre_rom smpre_cached smpre_shadow GRing.Theory.
#[local] Open Scope package_scope.

Section Erasure.
Context (T : thf).

Definition smpre_erase (h : heap) : heap :=
  remm (remm (remm (remm h (plants_loc T).1) (queries_loc T).1)
    (outputs_loc T).1) image_loc.1.

Lemma smpre_erase_empty : smpre_erase empty_heap = empty_heap.
Proof.
apply/eq_fmap => k.
rewrite /smpre_erase !remmE !emptymE.
by case: (k == image_loc.1); case: (k == (outputs_loc T).1);
  case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma smpre_erase_get h (l : Location) :
  l.1 != (plants_loc T).1 -> l.1 != (queries_loc T).1 ->
  l.1 != (outputs_loc T).1 -> l.1 != image_loc.1 ->
  get_heap (smpre_erase h) l = get_heap h l.
Proof.
move=> hp hq ho hb.
by rewrite /get_heap /smpre_erase !remmE (negbTE hp) (negbTE hq) (negbTE ho) (negbTE hb).
Qed.

Lemma smpre_erase_put h (l : Location) (v : l) :
  l.1 != (plants_loc T).1 -> l.1 != (queries_loc T).1 ->
  l.1 != (outputs_loc T).1 -> l.1 != image_loc.1 ->
  smpre_erase (set_heap h l v) = set_heap (smpre_erase h) l v.
Proof.
move=> hp hq ho hb.
apply/eq_fmap => k.
rewrite /smpre_erase /set_heap !remmE !setmE !remmE.
case: (k =P l.1) => [->|hk].
- by rewrite (negbTE hp) (negbTE hq) (negbTE ho) (negbTE hb).
- by case: (k == image_loc.1); case: (k == (outputs_loc T).1);
  case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma smpre_erase_plants h ps : smpre_erase (set_heap h (plants_loc T) ps) = smpre_erase h.
Proof.
apply/eq_fmap => k.
rewrite /smpre_erase /set_heap !remmE !setmE.
by case: (k == image_loc.1); case: (k == (outputs_loc T).1);
  case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma smpre_erase_queries h qs : smpre_erase (set_heap h (queries_loc T) qs) = smpre_erase h.
Proof.
apply/eq_fmap => k.
rewrite /smpre_erase /set_heap !remmE !setmE.
by case: (k == image_loc.1); case: (k == (outputs_loc T).1);
  case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma smpre_erase_outputs h v : smpre_erase (set_heap h (outputs_loc T) v) = smpre_erase h.
Proof.
apply/eq_fmap => k.
rewrite /smpre_erase /set_heap !remmE !setmE.
by case: (k == image_loc.1); case: (k == (outputs_loc T).1);
  case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma smpre_erase_image h v : smpre_erase (set_heap h image_loc v) = smpre_erase h.
Proof.
apply/eq_fmap => k.
rewrite /smpre_erase /set_heap !remmE !setmE.
by case: (k == image_loc.1); case: (k == (outputs_loc T).1);
  case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma smpre_erase_frame (L : Locations)
    (hloc : forall l : Location, fhas L l ->
      [/\ l.1 != (plants_loc T).1, l.1 != (queries_loc T).1,
      l.1 != (outputs_loc T).1 & l.1 != image_loc.1])
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  completed_run c (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run c h).
Proof.
have hk : (\dlet_(s <- dunit (smpre_erase h)) completed_run c s) =
    lift_heap (fun s => dunit (smpre_erase s)) (completed_run c h).
{ eapply completed_kernel_frame with (L := L)
      (K := fun s => dunit (smpre_erase s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    have [hp hq ho hb] := hloc l hl.
    exact: smpre_erase_get.
  - move=> s l v hl.
    have [hp hq ho hb] := hloc l hl.
    by rewrite dmarginE dlet_unit_ext smpre_erase_put.
  - exact: vc. }
rewrite dlet_unit_ext in hk.
rewrite hk /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma smpre_erase_locations l : fhas (smpre_cached.locations T) l ->
  [/\ l.1 != (plants_loc T).1, l.1 != (queries_loc T).1,
      l.1 != (outputs_loc T).1 & l.1 != image_loc.1].
Proof.
move=> hl.
fmap_invert hl; by [].
Qed.

Lemma smpre_erase_read h x :
  completed_run (read_hash T x) (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (read_hash T x) h).
Proof.
eapply smpre_erase_frame with (L := smpre_cached.locations T).
- exact: smpre_erase_locations.
- exact: smpre_read_valid.
Qed.

Lemma smpre_erase_seed h :
  completed_run (get_pp T) (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (get_pp T) h).
Proof.
eapply smpre_erase_frame with (L := smpre_cached.locations T).
- exact: smpre_erase_locations.
- exact: smpre_seed_valid.
Qed.

Lemma smpre_erase_dist {A : choice_type} (d : dist A) h :
  completed_run d (smpre_erase h) = dmargin (tw_pair smpre_erase) (completed_run d h).
Proof.
eapply smpre_erase_frame with (L := emptym).
- move=> l hl.
  exfalso; exact: fhas_empty hl.
- exact: prog_valid.
Qed.

Lemma smpre_erase_bind {A B : choiceType} (c0 c1 : raw_code A)
    (k0 k1 : A -> raw_code B) h :
  completed_run c0 (smpre_erase h) = dmargin (tw_pair smpre_erase) (completed_run c1 h) ->
  (forall x s, completed_run (k0 x) (smpre_erase s) =
    dmargin (tw_pair smpre_erase) (completed_run (k1 x) s)) ->
  completed_run (bind c0 k0) (smpre_erase h) =
    dmargin (tw_pair smpre_erase) (completed_run (bind c1 k1) h).
Proof.
move=> hc hk.
rewrite !completed_run_bind hc dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[[x|] s] /=.
- exact: hk.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma smpre_erase_record C h x y :
  completed_run (ret y) (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (record T C x y) h).
Proof.
rewrite smpre_record_run dmarginE dlet_unit_ext /tw_pair /=.
rewrite /smpre_record_heap.
case: (C x.1.2) => //.
by rewrite smpre_erase_image smpre_erase_outputs.
Qed.

Lemma smpre_erase_cache h j t y :
  completed_run (tgts ← get (targets_loc T) ;;
    #put (targets_loc T) := setm tgts j (t, y) ;; ret y) (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (smpre_cache T j t y) h).
Proof.
rewrite smpre_cache_run /= smpre_erase_get // dmarginE dlet_unit_ext /tw_pair /=.
by rewrite /smpre_cache_heap smpre_erase_image smpre_erase_put.
Qed.

Lemma smpre_erase_plantcache h j t pp x :
  completed_run (y ← read_hash T ((pp, t), x) ;;
    tgts ← get (targets_loc T) ;;
    #put (targets_loc T) := setm tgts j (t, y) ;; ret y) (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run
    (y ← read_hash T ((pp, t), x) ;;
     ps ← get (plants_loc T) ;;
     #put (plants_loc T) := (((pp, t), x), y) :: ps ;;
     smpre_cache T j t y) h).
Proof.
apply: smpre_erase_bind; first exact: smpre_erase_read.
move=> y s; cbn [completed_run].
rewrite -(smpre_erase_plants s ((((pp, t), x), y) :: get_heap s (plants_loc T))).
exact: smpre_erase_cache.
Qed.

Lemma smpre_erase_query C p q b h t :
  completed_run (resolve (SMPRE_cached T C p q b) (PQUERY, (th_T T, th_N T)) t)
    (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (query_body T C p true t) h).
Proof.
rewrite /SMPRE_cached /resolve /= coerce_kleisliE /query_body /smud_shadow.query_body.
cbn [bind completed_run].
rewrite [LHS]completed_assert.
case: (C t); last by rewrite assertD_false completed_bind_fail dmarginE dlet_unit_ext.
rewrite assertD_true; cbn [bind completed_run].
rewrite smpre_erase_get // [LHS]completed_assert.
case: (~~ get_heap h ud_rev_loc);
  last by rewrite assertD_false completed_bind_fail dmarginE dlet_unit_ext.
rewrite assertD_true; cbn [bind completed_run].
rewrite smpre_erase_get // [LHS]completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat;
  last by rewrite assertD_false completed_bind_fail dmarginE dlet_unit_ext.
rewrite assertD_true [LHS]completed_assert.
case: (t \notin get_heap h (ud_tws_loc T));
  last by rewrite assertD_false completed_bind_fail dmarginE dlet_unit_ext.
rewrite assertD_true; cbn [bind completed_run].
repeat setoid_rewrite bind_assoc.
cbn [bind].
rewrite -smpre_erase_put //.
apply: smpre_erase_bind; first exact: smpre_erase_seed.
move=> pp s.
apply: smpre_erase_bind; first exact: smpre_erase_dist.
move=> x s'; exact: smpre_erase_plantcache.
Qed.

Lemma smpre_erase_read_record C h x :
  completed_run (read_hash T x) (smpre_erase h) =
  dmargin (tw_pair smpre_erase)
    (completed_run (y ← read_hash T x ;; record T C x y) h).
Proof.
rewrite -{1}(bind_ret _ (read_hash T x)).
apply: smpre_erase_bind; first exact: smpre_erase_read.
move=> y s; exact: smpre_erase_record.
Qed.

Lemma smpre_erase_hash C q h x :
  completed_run (rom_charge 4001 q ;; read_hash T x) (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (hash_body T C q x) h).
Proof.
rewrite /hash_body /smud_shadow.hash_body bind_assoc.
apply: smpre_erase_bind.
- eapply smpre_erase_frame with (L := smpre_cached.locations T).
  + exact: smpre_erase_locations.
  + exact: smpre_charge_valid.
- move=> u s; cbn [bind completed_run].
  rewrite -(smpre_erase_queries s
    (if C x.1.2 then project_input T x :: get_heap s (queries_loc T)
     else get_heap s (queries_loc T))).
  exact: smpre_erase_read_record.
Qed.

Lemma smpre_erase_check C p q b h j m :
  completed_run (resolve (SMPRE_cached T C p q b) (PCHECK, ('nat × th_M T, 'bool)) (j, m))
    (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (check_body T C q b j m) h).
Proof.
rewrite /SMPRE_cached /resolve /= coerce_kleisliE /check_body.
cbn [completed_run].
rewrite smpre_erase_get // !completed_assert.
case: (get_heap h ud_rev_loc); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite smpre_erase_get //.
case: (getm _ j) => [[t y]|]; last by rewrite /= dmarginE dlet_unit_ext.
eapply smpre_erase_bind with (c0 := get_pp T) (c1 := get_pp T).
- exact: smpre_erase_seed.
- move=> pp s.
  change (completed_run (rom_charge 4001 q ;;
    z ← read_hash T ((pp, t), m) ;; ret (if b then z == y else false)) (smpre_erase s) =
    dmargin (tw_pair smpre_erase) (completed_run
      (z ← hash_body T C q ((pp, t), m) ;; ret (if b then z == y else false)) s)).
  rewrite -[in LHS]bind_assoc.
  apply: smpre_erase_bind; first exact: smpre_erase_hash.
  move=> z s'; by rewrite /= dmarginE dlet_unit_ext.
Qed.

Lemma smpre_erase_original C p q b (o : opsig) (x : src o) h :
  fhas (I_SMPRE_rom T) o ->
  completed_run (resolve (SMPRE_cached T C p q b) o x) (smpre_erase h) =
  dmargin (tw_pair smpre_erase) (completed_run (resolve (SMPRE_cached T C p q b) o x) h).
Proof.
move=> ho; eapply smpre_erase_frame with (L := smpre_cached.locations T).
- exact: smpre_erase_locations.
- exact: (valid_resolve _ _ _ _ o x (pack_valid (SMPRE_cached T C p q b)) ho).
Qed.

Lemma smpre_erase_oracle C p q b (o : opsig) (x : src o) h :
  fhas (I_SMPRE_rom T) o ->
  completed_run (resolve (SMPRE_cached T C p q b) o x) (smpre_erase h) =
  dmargin (tw_pair smpre_erase)
    (completed_run (resolve (smpre_shadow_game T C p q true b) o x) h).
Proof.
move=> ho; have hf := smpre_erase_original C p q b o x h ho.
fmap_invert ho.
- rewrite query_resolve; exact: smpre_erase_query.
- rewrite /SMPRE_cached /smpre_shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- case: x => j m in hf *; rewrite check_resolve; exact: smpre_erase_check.
- case: x => t m in hf *.
  rewrite /SMPRE_cached /smpre_shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- rewrite hash_resolve /SMPRE_cached /resolve /= coerce_kleisliE.
  exact: smpre_erase_hash.
Qed.

Lemma smpre_erase_adaptive C p q b (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) h :
  completed_run (code_link c (SMPRE_cached T C p q b)) (smpre_erase h) =
  dmargin (tw_pair (smpre_erase))
    (completed_run (code_link c (smpre_shadow_game T C p q true b)) h).
Proof.
have hn l : fhas L l -> forall l' : Location,
    fhas (smpre_shadow.locations T) l' -> l.1 != l'.1.
{ move=> hl l' hl'.
  have hnot := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  move/negP: hnot; apply.
  rewrite he.
  exact: fhas_in hl'. }
have hk : (\dlet_(s <- dunit (smpre_erase h))
      completed_run (code_link c (SMPRE_cached T C p q b)) s) =
    lift_heap (fun s => dunit (smpre_erase s))
      (completed_run (code_link c (smpre_shadow_game T C p q true b)) h).
{ eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
    (I := I_SMPRE_rom T) (K := fun s => dunit (smpre_erase s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    apply: smpre_erase_get; apply: (hn l hl); rewrite /smpre_shadow.locations; fmap_solve.
  - move=> s l v hl.
    rewrite dmarginE dlet_unit_ext.
    congr (dunit _).
    apply: smpre_erase_put; apply: (hn l hl); rewrite /smpre_shadow.locations; fmap_solve.
  - by [].
  - move=> o x ho s hp.
    rewrite dlet_unit_ext (smpre_erase_oracle C p q b o x s ho).
    rewrite /lift_heap dmarginE.
    apply: eq_dlet => -[a s'].
    by rewrite dmarginE dlet_unit_ext.
  - by move=> o x ho s _ out hout.
  - exact: vc.
  - by []. }
rewrite dlet_unit_ext in hk.
rewrite hk /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma smpre_erase_event C p q b (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c)
    h (E : pred A) :
  \P_[Pr_code (code_link c (SMPRE_cached T C p q b)) (smpre_erase h)]
    [pred out | E out.1] =
  \P_[Pr_code (code_link c (smpre_shadow_game T C p q true b)) h]
    [pred out | E out.1].
Proof.
rewrite -[LHS]completed_run_event -[RHS]completed_run_event.
rewrite (smpre_erase_adaptive C p q b L sepL c vc h) pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

Lemma smpre_erase_output C p q b (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) h :
  dfst (Pr_code (code_link c (SMPRE_cached T C p q b)) (smpre_erase h)) =
  dfst (Pr_code (code_link c (smpre_shadow_game T C p q true b)) h).
Proof.
apply: distr_ext => a.
rewrite [LHS]pr_pred1 [RHS]pr_pred1 !pr_dmargin.
exact: (smpre_erase_event C p q b L sepL c vc h (pred1 a)).
Qed.

End Erasure.
