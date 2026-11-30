(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_erasure

    The real proof model has the original SMTCR_rom observations.
    Its seed log, target outputs and collision flag are erased. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow heap_erasure completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Erasure.
Context (T : thf).

Definition ghost_ids := [:: (row_loc T).1; (seeds_loc T).1;
  (targets_loc T).1; hit_loc.1].
Definition erase := erase_heap ghost_ids.

Lemma erase_get h (l : Location) : l.1 \notin ghost_ids ->
  get_heap (erase h) l = get_heap h l.
Proof. exact: erase_heap_get. Qed.

Lemma erase_put h (l : Location) (v : l) : l.1 \notin ghost_ids ->
  erase (set_heap h l v) = set_heap (erase h) l v.
Proof. exact: erase_heap_put. Qed.

Lemma erase_hidden h (l : Location) (v : l) : l.1 \in ghost_ids ->
  erase (set_heap h l v) = erase h.
Proof. exact: erase_heap_hidden. Qed.

Lemma erase_original C p q b o x h : fhas (I_SMTCR_rom T) o ->
  completed_run (resolve (SMTCR_rom T C p q b) o x) (erase h) =
  dmargin (tw_pair erase) (completed_run (resolve (SMTCR_rom T C p q b) o x) h).
Proof.
move=> ho.
apply: (erase_heap_frame ghost_ids (smtcr_rom.locations T)).
- move=> l hl.
  fmap_invert hl; by [].
- exact: valid_resolve _ _ _ _ _ _ (pack_valid (SMTCR_rom T C p q b)) ho.
Qed.

Lemma erase_read h x :
  completed_run (read_hash T x) (erase h) =
  dmargin (tw_pair erase) (completed_run (read_hash T x) h).
Proof.
apply: (erase_heap_frame ghost_ids (smtcr_rom.locations T)).
- move=> l hl.
  fmap_invert hl; by [].
- exact: smtcr_rom.read_hash_valid.
Qed.

Lemma erase_seed h :
  completed_run (get_pp T) (erase h) =
  dmargin (tw_pair erase) (completed_run (get_pp T) h).
Proof.
apply: (erase_heap_frame ghost_ids (smtcr_rom.locations T)).
- move=> l hl.
  fmap_invert hl; by [].
- exact: smtcr_rom.get_pp_valid.
Qed.

Lemma erase_charge q h :
  completed_run (rom_charge 4101 q) (erase h) =
  dmargin (tw_pair erase) (completed_run (rom_charge 4101 q) h).
Proof.
apply: (erase_heap_frame ghost_ids [fmap count_loc]).
- move=> l hl.
  fmap_invert hl; by [].
Qed.

Lemma erase_mark h x y :
  completed_run (ret tt) (erase h) =
  dmargin (tw_pair erase) (completed_run (mark T x y) h).
Proof.
rewrite /mark /= dmarginE dlet_unit_ext /tw_pair /=.
by rewrite erase_hidden.
Qed.

Lemma erase_query C p h t m :
  completed_run (smtcr_rom.query_body T C p t m) (erase h) =
  dmargin (tw_pair erase) (completed_run (query_body T C p true t m) h).
Proof.
rewrite /smtcr_rom.query_body /query_body.
rewrite !completed_assert.
case: (C t); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (~~ get_heap h tcr_rev_loc); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (size (get_heap h (tcr_tws_loc T)) < p)%nat;
  last by rewrite dmarginE dlet_unit_ext.
case: (t \notin get_heap h (tcr_tws_loc T));
  last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get //.
rewrite -erase_put //.
rewrite -erase_put //.
rewrite /read_row bind_assoc.
apply: completed_transport_bind; first exact: erase_seed.
move=> pp s.
rewrite -{1}(bind_ret _ (read_hash T ((pp, t), m))).
apply: completed_transport_bind; first exact: erase_read.
move=> y s' /=.
by rewrite dmarginE dlet_unit_ext /tw_pair /= erase_hidden.
Qed.

Lemma erase_check b q h j m :
  completed_run (smtcr_rom.check_body T q b j m) (erase h) =
  dmargin (tw_pair erase) (completed_run (check_body T q b j m) h).
Proof.
rewrite /smtcr_rom.check_body /check_body.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (get_heap h tcr_rev_loc); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get //.
case: (getm (get_heap h (tcr_tgts_loc T)) j) => [[t0 m0]|];
  last by rewrite /= dmarginE dlet_unit_ext.
apply: completed_transport_bind; first exact: erase_charge.
move=> u s.
apply: completed_transport_bind; first exact: erase_seed.
move=> pp s'.
apply: completed_transport_bind; first exact: erase_read.
move=> y s''.
rewrite /mark.
cbn [bind completed_run].
rewrite -(erase_hidden s'' hit_loc
  (get_heap s'' hit_loc || collision T (get_heap s'' (tcr_pp_loc T))
    (get_heap s'' (targets_loc T)) ((pp, t0), m) y)%bool) //.
apply: completed_transport_bind; first exact: erase_read.
move=> y0 s''' /=.
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma erase_hash q h x :
  completed_run (rom_charge 4101 q ;; read_hash T x) (erase h) =
  dmargin (tw_pair erase) (completed_run (hash_body T q x) h).
Proof.
rewrite /hash_body.
apply: completed_transport_bind; first exact: erase_charge.
move=> u s.
change (completed_run (read_hash T x) (erase s) =
  dmargin (tw_pair erase) (completed_run
    (y ← read_hash T x ;;
      (if get_heap s tcr_rev_loc then mark T x y else ret tt) ;; ret y)
    (set_heap s (seeds_loc T)
      (if get_heap s tcr_rev_loc then get_heap s (seeds_loc T)
       else x.1.1 :: get_heap s (seeds_loc T))))).
rewrite -(erase_hidden s (seeds_loc T)
  (if get_heap s tcr_rev_loc then get_heap s (seeds_loc T)
   else x.1.1 :: get_heap s (seeds_loc T))) //.
rewrite -{1}(bind_ret _ (read_hash T x)).
apply: completed_transport_bind; first exact: erase_read.
move=> y s'.
case: (get_heap s tcr_rev_loc); last by rewrite /= dmarginE dlet_unit_ext.
rewrite /mark /= dmarginE dlet_unit_ext /tw_pair /=.
by rewrite erase_hidden.
Qed.

Lemma erase_oracle C p q b (o : opsig) (x : src o) h :
  fhas (I_SMTCR_rom T) o ->
  completed_run (resolve (SMTCR_rom T C p q b) o x) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (resolve (shadow_game T C p q true b) o x) h).
Proof.
move=> ho.
have hf := erase_original C p q b o x h ho.
fmap_invert ho.
- case: x => t m in hf *.
  rewrite smtcr_rom.query_resolve /shadow_game /resolve /= coerce_kleisliE.
  exact: erase_query.
- case: x in hf *.
  rewrite /SMTCR_rom /shadow_game /resolve /= coerce_kleisliE /flush in hf *.
  exact: hf.
- case: x => j m in hf *.
  rewrite smtcr_rom.check_resolve /shadow_game /resolve /= coerce_kleisliE.
  exact: erase_check.
- case: x => t m in hf *.
  rewrite /SMTCR_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  rewrite coerce_kleisliE.
  rewrite !completed_assert in hf *.
  case: (C t) in hf * => /=; first by rewrite dmarginE dlet_unit_ext.
  case: (get_heap h tcr_rev_loc); exact: hf.
- rewrite /SMTCR_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_hash.
Qed.

Lemma erase_adaptive C p q b (L : Locations)
    (sepL : fseparate L (smtcr_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMTCR_rom T) c) h :
  completed_run (code_link c (SMTCR_rom T C p q b)) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (code_link c (shadow_game T C p q true b)) h).
Proof.
have hn l : fhas L l -> l.1 \notin ghost_ids.
{ move=> hl.
  have hs := notin_has_separate _ _ _ hl sepL.
  rewrite /smtcr_shadow.locations domm_mkfmap !inE /= !negb_or in hs.
  rewrite /ghost_ids !inE /= !negb_or.
  do 6 (move/andP: hs => [_ hs]).
  exact: hs. }
eapply completed_transport_link with (L := L) (I := I_SMTCR_rom T).
- move=> s l hl; exact: erase_get (hn l hl).
- move=> s l v hl; exact: erase_put (hn l hl).
- move=> o x ho s; exact: erase_oracle.
- exact: vc.
Qed.

Lemma erase_event C p q b (L : Locations)
    (sepL : fseparate L (smtcr_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMTCR_rom T) c)
    h (E : pred A) :
  \P_[Pr_code (code_link c (SMTCR_rom T C p q b)) (erase h)]
    [pred out | E out.1] =
  \P_[Pr_code (code_link c (shadow_game T C p q true b)) h]
    [pred out | E out.1].
Proof.
rewrite -[LHS]completed_run_event -[RHS]completed_run_event.
rewrite (erase_adaptive C p q b L sepL c vc h) pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

End Erasure.
