(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_erasure

    Remove the hidden plants and query log from the shadow execution.
    These two locations affect neither observations nor protocol guards. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_invariant completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow GRing.Theory.
#[local] Open Scope package_scope.

Section Erasure.
Context (F : khf).

Definition prf_erase (h : heap) : heap :=
  remm (remm h (plants_loc F).1) (queries_loc F).1.

Lemma prf_erase_empty : prf_erase empty_heap = empty_heap.
Proof.
apply/eq_fmap => k.
rewrite /prf_erase !remmE !emptymE.
by case: (k == (queries_loc F).1); case: (k == (plants_loc F).1).
Qed.

Lemma prf_erase_get h (l : Location) :
  l.1 != (plants_loc F).1 -> l.1 != (queries_loc F).1 ->
  get_heap (prf_erase h) l = get_heap h l.
Proof.
move=> hp hq.
by rewrite /get_heap /prf_erase !remmE (negbTE hp) (negbTE hq).
Qed.

Lemma prf_erase_put h (l : Location) (v : l) :
  l.1 != (plants_loc F).1 -> l.1 != (queries_loc F).1 ->
  prf_erase (set_heap h l v) = set_heap (prf_erase h) l v.
Proof.
move=> hp hq.
apply/eq_fmap => k.
rewrite /prf_erase /set_heap !remmE !setmE !remmE.
case: (k =P l.1) => [->|hk].
- by rewrite (negbTE hp) (negbTE hq).
- by case: (k == (queries_loc F).1); case: (k == (plants_loc F).1).
Qed.

Lemma prf_erase_plants h ps : prf_erase (set_heap h (plants_loc F) ps) = prf_erase h.
Proof.
apply/eq_fmap => k.
rewrite /prf_erase /set_heap !remmE !setmE.
by case: (k == (queries_loc F).1); case: (k == (plants_loc F).1).
Qed.

Lemma prf_erase_queries h qs : prf_erase (set_heap h (queries_loc F) qs) = prf_erase h.
Proof.
apply/eq_fmap => k.
rewrite /prf_erase /set_heap !remmE !setmE.
by case: (k == (queries_loc F).1); case: (k == (plants_loc F).1).
Qed.

Lemma prf_erase_frame (L : Locations)
    (hloc : forall l : Location, fhas L l ->
      l.1 != (plants_loc F).1 /\ l.1 != (queries_loc F).1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  completed_run c (prf_erase h) =
  dmargin (tw_pair prf_erase) (completed_run c h).
Proof.
have hk : (\dlet_(s <- dunit (prf_erase h)) completed_run c s) =
    lift_heap (fun s => dunit (prf_erase s)) (completed_run c h).
{ eapply completed_kernel_frame with (L := L)
      (K := fun s => dunit (prf_erase s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    have [hp hq] := hloc l hl.
    exact: prf_erase_get.
  - move=> s l v hl.
    have [hp hq] := hloc l hl.
    by rewrite dmarginE dlet_unit_ext prf_erase_put.
  - exact: vc. }
rewrite dlet_unit_ext in hk.
rewrite hk /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma prf_erase_locations l : fhas (prf_rom.locations F) l ->
  l.1 != (plants_loc F).1 /\ l.1 != (queries_loc F).1.
Proof.
move=> hl.
fmap_invert hl; by [].
Qed.

Lemma prf_erase_read h x :
  completed_run (read_hash F x) (prf_erase h) =
  dmargin (tw_pair prf_erase) (completed_run (read_hash F x) h).
Proof.
eapply prf_erase_frame with (L := prf_rom.locations F).
- exact: prf_erase_locations.
- exact: read_hash_valid.
Qed.

Lemma prf_erase_seed h :
  completed_run (get_key F) (prf_erase h) =
  dmargin (tw_pair prf_erase) (completed_run (get_key F) h).
Proof.
eapply prf_erase_frame with (L := prf_rom.locations F).
- exact: prf_erase_locations.
- exact: get_key_valid.
Qed.

Lemma prf_erase_dist {A : choice_type} (d : dist A) h :
  completed_run d (prf_erase h) = dmargin (tw_pair prf_erase) (completed_run d h).
Proof.
eapply prf_erase_frame with (L := emptym).
- move=> l hl.
  exfalso; exact: fhas_empty hl.
- exact: prog_valid.
Qed.

Lemma prf_erase_bind {A B : choiceType} (c0 c1 : raw_code A)
    (k0 k1 : A -> raw_code B) h :
  completed_run c0 (prf_erase h) = dmargin (tw_pair prf_erase) (completed_run c1 h) ->
  (forall x s, completed_run (k0 x) (prf_erase s) =
    dmargin (tw_pair prf_erase) (completed_run (k1 x) s)) ->
  completed_run (bind c0 k0) (prf_erase h) =
    dmargin (tw_pair prf_erase) (completed_run (bind c1 k1) h).
Proof.
move=> hc hk.
rewrite !completed_run_bind hc dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[[x|] s] /=.
- exact: hk.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma prf_erase_plant (d : raw_code (kh_N F)) h m :
  completed_run d (prf_erase h) = dmargin (tw_pair prf_erase) (completed_run d h) ->
  completed_run d (prf_erase h) =
  dmargin (tw_pair prf_erase)
    (completed_run (y ← d ;; ps ← get (plants_loc F) ;;
      #put (plants_loc F) := (m, y) :: ps ;; ret y) h).
Proof.
move=> hd.
rewrite -{1}(bind_ret _ d).
apply: prf_erase_bind; first exact: hd.
move=> y s /=.
by rewrite dmarginE dlet_unit_ext /tw_pair /= prf_erase_plants.
Qed.

Lemma prf_erase_query p q b h m key :
  get_heap h (prf_k_loc F) = Some key ->
  completed_run (resolve (PRF_rom F p q b) (FQUERY, (kh_M F, kh_N F)) m)
    (prf_erase h) =
  dmargin (tw_pair prf_erase) (completed_run (query_body F p b m) h).
Proof.
move=> hk.
rewrite /PRF_rom /resolve /= coerce_kleisliE /query_body.
cbn [bind completed_run].
rewrite prf_erase_get // !completed_assert.
case: (_ < p)%nat; last by rewrite dmarginE dlet_unit_ext.
case: (m \notin _); last by rewrite dmarginE dlet_unit_ext.
cbn [bind completed_run].
rewrite -prf_erase_put //.
case: b.
- apply: prf_erase_bind; first exact: prf_erase_seed.
  move=> k s.
  apply: prf_erase_plant. exact: prf_erase_read.
- rewrite /get_key.
  cbn [bind completed_run].
  rewrite get_set_heap_neq // hk.
  cbn [bind completed_run].
  rewrite bind_ret.
  apply: prf_erase_plant. exact: prf_erase_dist.
Qed.

Lemma prf_erase_hash q h x :
  completed_run (rom_charge 4101 q ;; read_hash F x) (prf_erase h) =
  dmargin (tw_pair prf_erase) (completed_run (hash_body F q x) h).
Proof.
rewrite /hash_body.
apply: prf_erase_bind.
- eapply prf_erase_frame with (L := prf_rom.locations F).
  + exact: prf_erase_locations.
  + exact: charge_valid.
- move=> u s /=.
  rewrite -(prf_erase_queries s (x.1 :: get_heap s (queries_loc F))).
  exact: prf_erase_read.
Qed.

Definition prf_seeded (h : heap) : Prop := is_true (isSome (get_heap h (prf_k_loc F))).

Lemma prf_seeded_put h (l : Location) (v : l) :
  l.1 != (prf_k_loc F).1 -> prf_seeded h -> prf_seeded (set_heap h l v).
Proof. move=> hl; by rewrite /prf_seeded get_set_heap_neq // eq_sym. Qed.

Lemma prf_seeded_key : completed_preserves prf_seeded (get_key F).
Proof.
apply: prf_key_preserves => h k hs.
by rewrite /prf_seeded get_set_heap_eq.
Qed.

Lemma prf_seeded_read x : completed_preserves prf_seeded (read_hash F x).
Proof.
apply: prf_read_preserves => h y hs.
exact: prf_seeded_put hs.
Qed.

Lemma prf_seeded_query p b m : completed_preserves prf_seeded (query_body F p b m).
Proof.
move=> h hs out.
rewrite /query_body.
cbn [bind completed_run].
rewrite !completed_assert.
case: (_ < p)%nat; last by move=> /in_dunit ->.
case: (m \notin _); last by move=> /in_dunit ->.
cbn [bind completed_run].
set s := set_heap h (prf_qs_loc F) _.
have hs' : prf_seeded s by exact: prf_seeded_put hs.
apply: (completed_preserves_bind _ _ _ prf_seeded_key _ s hs' out).
move=> k.
apply: completed_preserves_bind.
- case: b; first exact: prf_seeded_read.
  exact: smud_shadow_invariant.completed_dist_preserves.
- move=> y h' hs'' out' /= /in_dunit -> /=.
  exact: prf_seeded_put hs''.
Qed.

Lemma prf_seeded_hash q x : completed_preserves prf_seeded (hash_body F q x).
Proof.
move=> h hs out.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case: (_ < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail. by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
apply: prf_seeded_read.
by rewrite /prf_seeded !get_set_heap_neq.
Qed.

Lemma prf_seeded_oracle p q b (o : opsig) (x : src o) :
  fhas (I_PRF_rom F) o ->
  completed_preserves prf_seeded (resolve (prf_shadow_game F p q b) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite shadow_query_resolve. exact: prf_seeded_query.
- rewrite shadow_hash_resolve. exact: prf_seeded_hash.
Qed.

Lemma prf_erase_oracle p q b (o : opsig) (x : src o) h :
  fhas (I_PRF_rom F) o -> prf_seeded h ->
  completed_run (resolve (PRF_rom F p q b) o x) (prf_erase h) =
  dmargin (tw_pair prf_erase)
    (completed_run (resolve (prf_shadow_game F p q b) o x) h).
Proof.
move=> ho hs; fmap_invert ho.
- rewrite shadow_query_resolve.
  move: hs; rewrite /prf_seeded.
  case hk: (get_heap h (prf_k_loc F)) => [key|] // _.
  exact: prf_erase_query hk.
- rewrite shadow_hash_resolve /PRF_rom /resolve /= coerce_kleisliE.
  exact: prf_erase_hash.
Qed.

Lemma prf_erase_adaptive p q b (L : Locations)
    (sepL : fseparate L (prf_shadow.locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) h :
  prf_seeded h ->
  completed_run (code_link c (PRF_rom F p q b)) (prf_erase h) =
  dmargin (tw_pair (prf_erase))
    (completed_run (code_link c (prf_shadow_game F p q b)) h).
Proof.
move=> hs.
have hn l : fhas L l -> forall l' : Location,
    fhas (prf_shadow.locations F) l' -> l.1 != l'.1.
{ move=> hl l' hl'.
  have hnot := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  move/negP: hnot; apply.
  rewrite he.
  exact: fhas_in hl'. }
have hk : (\dlet_(s <- dunit (prf_erase h))
      completed_run (code_link c (PRF_rom F p q b)) s) =
    lift_heap (fun s => dunit (prf_erase s))
      (completed_run (code_link c (prf_shadow_game F p q b)) h).
{ eapply completed_kernel_link with (Inv := prf_seeded) (L := L)
    (I := I_PRF_rom F) (K := fun s => dunit (prf_erase s)) (h := h).
  - move=> s l hl s' /in_dunit ->.
    apply: prf_erase_get; apply: (hn l hl); rewrite /prf_shadow.locations; fmap_solve.
  - move=> s l v hl.
    rewrite dmarginE dlet_unit_ext.
    congr (dunit _).
    apply: prf_erase_put; apply: (hn l hl); rewrite /prf_shadow.locations; fmap_solve.
  - move=> s l v hl hp.
    apply: prf_seeded_put => //.
    apply: (hn l hl); rewrite /prf_shadow.locations; fmap_solve.
  - move=> o x ho s hp.
    rewrite dlet_unit_ext (prf_erase_oracle p q b o x s ho hp).
    rewrite /lift_heap dmarginE.
    apply: eq_dlet => -[a s'].
    by rewrite dmarginE dlet_unit_ext.
  - move=> o x ho.
    exact: prf_seeded_oracle.
  - exact: vc.
  - exact: hs. }
rewrite dlet_unit_ext in hk.
rewrite hk /lift_heap dmarginE.
apply: eq_dlet => -[a s].
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma prf_erase_event p q b (L : Locations)
    (sepL : fseparate L (prf_shadow.locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c)
    h (E : pred A) : prf_seeded h ->
  \P_[Pr_code (code_link c (PRF_rom F p q b)) (prf_erase h)]
    [pred out | E out.1] =
  \P_[Pr_code (code_link c (prf_shadow_game F p q b)) h]
    [pred out | E out.1].
Proof.
move=> hs.
rewrite -[LHS]completed_run_event -[RHS]completed_run_event.
rewrite (prf_erase_adaptive p q b L sepL c vc h hs) pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

Lemma prf_erase_output p q b (L : Locations)
    (sepL : fseparate L (prf_shadow.locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) h :
  prf_seeded h ->
  dfst (Pr_code (code_link c (PRF_rom F p q b)) (prf_erase h)) =
  dfst (Pr_code (code_link c (prf_shadow_game F p q b)) h).
Proof.
move=> hs.
apply: distr_ext => a.
rewrite [LHS]pr_pred1 [RHS]pr_pred1 !pr_dmargin.
exact: (prf_erase_event p q b L sepL c vc h (pred1 a) hs).
Qed.

End Erasure.
