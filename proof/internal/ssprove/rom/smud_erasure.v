(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_erasure

    Remove the hidden plants and query log from the shadow execution.
    These two locations affect neither observations nor protocol guards. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow GRing.Theory.
#[local] Open Scope package_scope.

Section Erasure.
Context (T : thf).

Definition erase (h : heap) : heap :=
  remm (remm h (plants_loc T).1) (queries_loc T).1.

Lemma erase_empty : erase empty_heap = empty_heap.
Proof.
apply/eq_fmap => k.
rewrite /erase !remmE !emptymE.
by case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma erase_get h (l : Location) :
  l.1 != (plants_loc T).1 -> l.1 != (queries_loc T).1 ->
  get_heap (erase h) l = get_heap h l.
Proof.
move=> hp hq.
by rewrite /get_heap /erase !remmE (negbTE hp) (negbTE hq).
Qed.

Lemma erase_put h (l : Location) (v : l) :
  l.1 != (plants_loc T).1 -> l.1 != (queries_loc T).1 ->
  erase (set_heap h l v) = set_heap (erase h) l v.
Proof.
move=> hp hq.
apply/eq_fmap => k.
rewrite /erase /set_heap !remmE !setmE !remmE.
case: (k =P l.1) => [->|hk].
- by rewrite (negbTE hp) (negbTE hq).
- by case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma erase_plants h ps : erase (set_heap h (plants_loc T) ps) = erase h.
Proof.
apply/eq_fmap => k.
rewrite /erase /set_heap !remmE !setmE.
by case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma erase_queries h qs : erase (set_heap h (queries_loc T) qs) = erase h.
Proof.
apply/eq_fmap => k.
rewrite /erase /set_heap !remmE !setmE.
by case: (k == (queries_loc T).1); case: (k == (plants_loc T).1).
Qed.

Lemma erase_frame (L : Locations)
    (hloc : forall l : Location, fhas L l ->
      l.1 != (plants_loc T).1 /\ l.1 != (queries_loc T).1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  completed_run c (erase h) =
  dmargin (tw_pair erase) (completed_run c h).
Proof.
have hk : (\dlet_(s <- dunit (erase h)) completed_run c s) =
    lift_heap (fun s => dunit (erase s)) (completed_run c h).
{ eapply completed_kernel_frame with (L := L)
      (K := fun s => dunit (erase s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    have [hp hq] := hloc l hl.
    exact: erase_get.
  - move=> s l v hl.
    have [hp hq] := hloc l hl.
    by rewrite dmarginE dlet_unit_ext erase_put.
  - exact: vc. }
rewrite dlet_unit_ext in hk.
rewrite hk /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma erase_locations l : fhas (smud_rom.locations T) l ->
  l.1 != (plants_loc T).1 /\ l.1 != (queries_loc T).1.
Proof.
move=> hl.
fmap_invert hl; by [].
Qed.

Lemma erase_read h x :
  completed_run (read_hash T x) (erase h) =
  dmargin (tw_pair erase) (completed_run (read_hash T x) h).
Proof.
eapply erase_frame with (L := smud_rom.locations T).
- exact: erase_locations.
- exact: read_hash_valid.
Qed.

Lemma erase_seed h :
  completed_run (get_pp T) (erase h) =
  dmargin (tw_pair erase) (completed_run (get_pp T) h).
Proof.
eapply erase_frame with (L := smud_rom.locations T).
- exact: erase_locations.
- exact: get_pp_valid.
Qed.

Lemma erase_dist {A : choice_type} (d : dist A) h :
  completed_run d (erase h) = dmargin (tw_pair erase) (completed_run d h).
Proof.
eapply erase_frame with (L := emptym).
- move=> l hl.
  exfalso; exact: fhas_empty hl.
- exact: prog_valid.
Qed.

Lemma erase_bind {A B : choiceType} (c0 c1 : raw_code A)
    (k0 k1 : A -> raw_code B) h :
  completed_run c0 (erase h) = dmargin (tw_pair erase) (completed_run c1 h) ->
  (forall x s, completed_run (k0 x) (erase s) =
    dmargin (tw_pair erase) (completed_run (k1 x) s)) ->
  completed_run (bind c0 k0) (erase h) =
    dmargin (tw_pair erase) (completed_run (bind c1 k1) h).
Proof.
move=> hc hk.
rewrite !completed_run_bind hc dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[[x|] s] /=.
- exact: hk.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma erase_read_plant h x :
  completed_run (read_hash T x) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (y ← read_hash T x ;;
      ps ← get (plants_loc T) ;;
      #put (plants_loc T) := (x, y) :: ps ;; ret y) h).
Proof.
rewrite -{1}(bind_ret _ (read_hash T x)).
apply: erase_bind; first exact: erase_read.
move=> y s /=.
by rewrite dmarginE dlet_unit_ext /tw_pair /= erase_plants.
Qed.

Lemma erase_real_query C p q h t :
  completed_run (resolve (SMUD_rom T C p q true) (UQUERY, (th_T T, th_N T)) t)
    (erase h) =
  dmargin (tw_pair erase) (completed_run (query_body T C p true t) h).
Proof.
rewrite /SMUD_rom /resolve /= coerce_kleisliE /query_body.
rewrite !completed_assert.
case: (C t); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (~~ get_heap h ud_rev_loc); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat;
  last by rewrite dmarginE dlet_unit_ext.
case: (t \notin get_heap h (ud_tws_loc T));
  last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite -erase_put //.
apply: erase_bind; first exact: erase_seed.
move=> pp s.
apply: erase_bind; first exact: erase_dist.
move=> x s'.
exact: erase_read_plant.
Qed.

Lemma erase_hash C q h x :
  completed_run (rom_charge 4001 q ;; read_hash T x) (erase h) =
  dmargin (tw_pair erase) (completed_run (hash_body T C q x) h).
Proof.
rewrite /hash_body.
apply: erase_bind.
- eapply erase_frame with (L := smud_rom.locations T).
  + exact: erase_locations.
  + exact: charge_valid.
- move=> u s /=.
  rewrite -(erase_queries s
    (if C x.1.2 then project_input T x :: get_heap s (queries_loc T)
     else get_heap s (queries_loc T))).
  exact: erase_read.
Qed.

Lemma erase_original C p q b (o : opsig) (x : src o) h :
  fhas (I_SMUD_rom T) o ->
  completed_run (resolve (SMUD_rom T C p q b) o x) (erase h) =
  dmargin (tw_pair erase) (completed_run (resolve (SMUD_rom T C p q b) o x) h).
Proof.
move=> ho.
eapply erase_frame with (L := smud_rom.locations T).
- exact: erase_locations.
- exact: (valid_resolve _ _ _ _ o x
    (pack_valid (SMUD_rom T C p q b)) ho).
Qed.

Lemma erase_real_oracle C p q (o : opsig) (x : src o) h :
  fhas (I_SMUD_rom T) o ->
  completed_run (resolve (SMUD_rom T C p q true) o x) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (resolve (shadow_game T C p q true) o x) h).
Proof.
move=> ho.
have hf := erase_original C p q true o x h ho.
fmap_invert ho.
- rewrite shadow_query_resolve.
  exact: erase_real_query.
- rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- case: x => t m in hf *.
  rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  exact: hf.
- rewrite /SMUD_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_hash.
Qed.

Lemma erase_sample_plant h x :
  completed_run (th_dN T) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (y ← th_dN T ;;
      ps ← get (plants_loc T) ;;
      #put (plants_loc T) := (x, y) :: ps ;; ret y) h).
Proof.
rewrite -{1}(bind_ret _ (th_dN T)).
apply: erase_bind; first exact: erase_dist.
move=> y s /=.
by rewrite dmarginE dlet_unit_ext /tw_pair /= erase_plants.
Qed.

Context (hM : LosslessCode (th_dM T)).

Lemma erase_ideal_query C p q h t pp :
  get_heap h (ud_pp_loc T) = Some pp ->
  completed_run (resolve (SMUD_rom T C p q false) (UQUERY, (th_T T, th_N T)) t)
    (erase h) =
  dmargin (tw_pair erase) (completed_run (query_body T C p false t) h).
Proof.
move=> hp.
rewrite /SMUD_rom /resolve /= coerce_kleisliE /query_body.
rewrite !completed_assert.
case: (C t); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (~~ get_heap h ud_rev_loc); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat;
  last by rewrite dmarginE dlet_unit_ext.
case: (t \notin get_heap h (ud_tws_loc T));
  last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite -erase_put // /get_pp.
cbn [bind completed_run].
rewrite get_set_heap_neq // hp.
cbn [bind completed_run].
rewrite bind_ret completed_dist_bind // dmargin_dlet_ext.
under eq_dlet do rewrite -erase_sample_plant.
apply: distr_ext => z.
by rewrite dletC pr_predT hM mul1r.
Qed.

End Erasure.
