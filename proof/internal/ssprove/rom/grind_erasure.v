(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_erasure

    The real proof model has the public option grinding observations.
    Its seed log, target outputs and collision flag are erased. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_sticky grind grind_shadow grind_search
  heap_erasure completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow.
#[local] Open Scope package_scope.

Section Erasure.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).

Definition ghost_ids := [:: (row_loc T).1; (seeds_loc T).1;
  hit_loc.1; (owners_loc T Mb).1; (targets_loc T Mb).1].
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

Lemma erase_original prp cap p q b o x h : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_run (resolve (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b) o x) (erase h) =
  dmargin (tw_pair erase) (completed_run (resolve (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b) o x) h).
Proof.
move=> ho.
apply: (erase_heap_frame ghost_ids (stcrp_option_rom.locations T Mb)).
- move=> l hl.
  fmap_invert hl; by [].
- exact: valid_resolve _ _ _ _ _ _ (pack_valid (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)) ho.
Qed.

Lemma erase_read h x :
  completed_run (read_hash T x) (erase h) =
  dmargin (tw_pair erase) (completed_run (read_hash T x) h).
Proof.
apply: (erase_heap_frame ghost_ids (stcrp_option_rom.locations T Mb)).
- move=> l hl.
  fmap_invert hl; by [].
- exact: stcrp_option_rom.read_hash_valid.
Qed.

Lemma erase_seed h :
  completed_run (get_pp T) (erase h) =
  dmargin (tw_pair erase) (completed_run (get_pp T) h).
Proof.
apply: (erase_heap_frame ghost_ids (stcrp_option_rom.locations T Mb)).
- move=> l hl.
  fmap_invert hl; by [].
- exact: stcrp_option_rom.get_pp_valid.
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
  dmargin (tw_pair erase) (completed_run (mark T Mb decode x y) h).
Proof.
rewrite /mark /= dmarginE dlet_unit_ext /tw_pair /=.
by rewrite erase_hidden.
Qed.

Lemma seed_result h pp s :
  (Some pp, s) \in dinsupp (completed_run (get_pp T) h) ->
  get_heap s (tcr_pp_loc T) = Some pp.
Proof.
rewrite /get_pp /=.
case he: (get_heap h (tcr_pp_loc T)) => [pp'|].
- by move=> /in_dunit [-> ->].
- rewrite completed_run_bind => /dinsupp_dlet [[[pp'|] h'] hh ho];
    last by move: ho; rewrite -in_dinsupp => /in_dunit.
  have hh' : h' = h := completed_stateless_state (th_dPP T) (prog_valid _) h _ hh.
  subst h'.
  move: ho; rewrite -in_dinsupp => /in_dunit [-> ->] /=.
  by rewrite get_set_heap_eq.
Qed.

Lemma erase_search prp pp h t m cs : get_heap h (tcr_pp_loc T) = Some pp ->
  completed_run (stcrp_option_rom.search T C Mb enc prp pp t m cs) (erase h) =
  dmargin (tw_pair erase) (completed_run (search T Mb C enc prp true t m cs) h).
Proof.
move=> hp.
eapply (search_transport T C Mb enc prp
  (fun x => read_hash T ((pp, x.1), x.2)) (read_row T true)
  (fun s => get_heap s (tcr_pp_loc T) = Some pp) erase t m _ _ cs h hp).
Unshelve.
- move=> i hc s hs out ho.
  have [hm _] := protected_row_code T s true (enc t m i) s (protected_refl T s) out ho.
  exact: hm pp hs.
- move=> i s hc hs.
  rewrite /read_row /get_pp.
  cbn [bind completed_run].
  rewrite hs.
  exact: erase_read.
Qed.

Lemma erase_query prp cap p h t m :
  completed_run (stcrp_option_rom.query_body T C Mb anchor enc prp cap p t m) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (query_body T Mb C anchor enc prp cap p true t m) h).
Proof.
rewrite /stcrp_option_rom.query_body /query_body.
rewrite !completed_assert.
case: (C t); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (~~ get_heap h tcr_rev_loc); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (size (get_heap h (tcr_tws_loc T)) < p)%nat;
  last by rewrite dmarginE dlet_unit_ext.
case: (anchor t \notin get_heap h (tcr_tws_loc T));
  last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite -erase_put //.
set s := set_heap h (tcr_tws_loc T) (rcons (get_heap h (tcr_tws_loc T)) (anchor t)).
rewrite -(erase_hidden s (owners_loc T Mb)
  (setm (get_heap s (owners_loc T Mb)) (anchor t) m)) //.
rewrite bind_assoc.
cbn [bind].
rewrite !completed_run_bind erase_seed dlet_dmargin_ext dmargin_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[pp|] s'] hs z' /=; last by
  rewrite dmarginE dlet_unit_ext.
have hp := seed_result _ pp s' hs.
rewrite !completed_run_bind (erase_search prp pp s' t m (iota 0 cap) hp)
  dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet_at => -[[[[y i]|]|] s''] /=;
  rewrite ?dmarginE ?dlet_unit_ext //.
cbn [completed_run].
rewrite erase_get // /tw_pair /=.
by rewrite erase_hidden // erase_put.
Qed.

Lemma erase_check b q h j m ctr :
  completed_run (stcrp_option_rom.check_body T C Mb enc q b j m ctr) (erase h) =
  dmargin (tw_pair erase) (completed_run (check_body T Mb decode C enc q b j m ctr) h).
Proof.
rewrite /stcrp_option_rom.check_body /check_body.
cbn [completed_run].
rewrite erase_get // !completed_assert.
case: (get_heap h tcr_rev_loc); last by rewrite dmarginE dlet_unit_ext.
rewrite /getSome.
cbn [bind completed_run].
rewrite erase_get //.
case: (get_heap h (tcr_pp_loc T)) => [pp|]; last by
  rewrite !probability.assertD_false !completed_bind_fail dmarginE dlet_unit_ext.
rewrite !probability.assertD_true.
cbn [bind completed_run].
rewrite erase_get //.
case: (getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j) => [[t0 [m0 i0]]|];
  last by rewrite /= dmarginE dlet_unit_ext.
case: (C (enc t0 m0 i0).1 && C (enc t0 m ctr).1 && (m != m0));
  last by rewrite /= dmarginE dlet_unit_ext.
apply: completed_transport_bind; first exact: erase_charge.
move=> u s.
apply: completed_transport_bind; first exact: erase_read.
move=> y s'.
rewrite /mark.
cbn [bind completed_run].
rewrite -(erase_hidden s' hit_loc
  (get_heap s' hit_loc || collision T Mb decode (get_heap s' (tcr_pp_loc T))
    (get_heap s' (targets_loc T Mb)) ((pp, (enc t0 m ctr).1), (enc t0 m ctr).2) y)%bool) //.
apply: completed_transport_bind; first exact: erase_read.
move=> y0 s'' /=.
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma erase_hash q h x :
  completed_run (rom_charge 4101 q ;; read_hash T x) (erase h) =
  dmargin (tw_pair erase) (completed_run (hash_body T Mb decode q x) h).
Proof.
rewrite /hash_body.
apply: completed_transport_bind; first exact: erase_charge.
move=> u s.
change (completed_run (read_hash T x) (erase s) =
  dmargin (tw_pair erase) (completed_run
    (y ← read_hash T x ;;
      (if get_heap s tcr_rev_loc then mark T Mb decode x y else ret tt) ;; ret y)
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

Lemma erase_oracle prp cap p q b (o : opsig) (x : src o) h :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_run (resolve (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b) o x) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (resolve (shadow_game T Mb decode C anchor enc prp cap p q true b) o x) h).
Proof.
move=> ho.
have hf := erase_original prp cap p q b o x h ho.
fmap_invert ho.
- case: x => t m in hf *.
  rewrite /stcrp_option_rom.STCRP_option_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_query.
- case: x in hf *.
  rewrite /stcrp_option_rom.STCRP_option_rom /shadow_game /resolve /= coerce_kleisliE /flush in hf *.
  exact: hf.
- case: x => j [m ctr] in hf *.
  rewrite /stcrp_option_rom.STCRP_option_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_check.
- case: x => t m in hf *.
  rewrite /stcrp_option_rom.STCRP_option_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  rewrite coerce_kleisliE.
  rewrite !completed_assert in hf *.
  case: (C t) in hf * => /=; first by rewrite dmarginE dlet_unit_ext.
  case: (get_heap h tcr_rev_loc); exact: hf.
- rewrite /stcrp_option_rom.STCRP_option_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_hash.
Qed.

Lemma erase_adaptive prp cap p q b (L : Locations)
    (sepL : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) h :
  completed_run (code_link c (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true b)) h).
Proof.
have hn l : fhas L l -> l.1 \notin ghost_ids.
{ move=> hl.
  have hs := notin_has_separate _ _ _ hl sepL.
  rewrite /grind_shadow.locations domm_mkfmap !inE /= !negb_or in hs.
  rewrite /ghost_ids !inE /= !negb_or.
  do 6 (move/andP: hs => [_ hs]).
  exact: hs. }
eapply completed_transport_link with (L := L) (I := stcrp_option_rom.I_STCRP_option_rom T Mb).
- move=> s l hl; exact: erase_get (hn l hl).
- move=> s l v hl; exact: erase_put (hn l hl).
- move=> o x ho s; exact: erase_oracle.
- exact: vc.
Qed.

Lemma erase_event prp cap p q b (L : Locations)
    (sepL : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c)
    h (E : pred A) :
  \P_[Pr_code (code_link c (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)) (erase h)]
    [pred out | E out.1] =
  \P_[Pr_code (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true b)) h]
    [pred out | E out.1].
Proof.
rewrite -[LHS]completed_run_event -[RHS]completed_run_event.
rewrite (erase_adaptive prp cap p q b L sepL c vc h) pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

End Erasure.
