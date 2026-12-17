(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.erasure

    The original erasure removes the selected input table by location
    identifier. It is independent of the type of the stored key. We
    use the original set of private identifiers for nominal separation,
    including the unused owner identifier, and reuse its HASH transport. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow grind_shadow grind_erasure
  heap_erasure completion completed_invariant.
From Shrincs.internal.ssprove.suf.grind Require Import experiment shadow.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow.
Import stcrp_option_strong_rom strong_shadow.
#[local] Open Scope package_scope.

Section Erasure.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)).

Lemma erase_original prp cap p q b o x h :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_run (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b) o x)
    (erase T Mb h) =
  dmargin (tw_pair (erase T Mb))
    (completed_run
      (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b) o x) h).
Proof.
move=> ho.
apply: (erase_heap_frame (ghost_ids T Mb) (stcrp_option_rom.locations T Mb)).
- move=> l hl.
  fmap_invert hl; by [].
- exact: valid_resolve _ _ _ _ _ _
    (pack_valid (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)) ho.
Qed.

Lemma erase_query prp cap p h t m :
  completed_run (stcrp_option_rom.query_body T C Mb anchor enc prp cap p t m) (erase T Mb h) =
  dmargin (tw_pair (erase T Mb))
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
rewrite bind_assoc.
cbn [bind].
rewrite !completed_run_bind erase_seed dlet_dmargin_ext dmargin_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[pp|] s'] hs z' /=; last by
  rewrite dmarginE dlet_unit_ext.
have hp := grind_erasure.seed_result T _ pp s' hs.
rewrite !completed_run_bind (erase_search T Mb C enc prp pp s' t m (iota 0 cap) hp)
  dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet_at => -[[[[y i]|]|] s''] /=;
  rewrite ?dmarginE ?dlet_unit_ext //.
cbn [completed_run].
rewrite erase_get // /tw_pair /=.
by rewrite erase_hidden // erase_put.
Qed.

Lemma erase_check b q h j m ctr :
  completed_run (stcrp_option_strong_rom.check_body T C Mb enc q b j m ctr) (erase T Mb h) =
  dmargin (tw_pair (erase T Mb)) (completed_run (check_body T Mb decode C enc q b j m ctr) h).
Proof.
rewrite /stcrp_option_strong_rom.check_body /check_body.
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
case: (C (enc t0 m0 i0).1 && C (enc t0 m ctr).1 && (enc t0 m ctr != enc t0 m0 i0));
  last by rewrite /= dmarginE dlet_unit_ext.
apply: completed_transport_bind; first exact: erase_charge.
move=> u s.
apply: completed_transport_bind; first exact: erase_read.
move=> y s'.
rewrite /mark.
cbn [bind completed_run].
rewrite -(erase_hidden T Mb s' hit_loc
  (get_heap s' hit_loc || collision T (row_input T) decode (get_heap s' (tcr_pp_loc T))
    (get_heap s' (targets_loc T (row_input T)))
    ((pp, (enc t0 m ctr).1), (enc t0 m ctr).2) y)%bool) //.
apply: completed_transport_bind; first exact: erase_read.
move=> y0 s'' /=.
by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma erase_oracle prp cap p q b (o : opsig) (x : src o) h :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_run (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b) o x)
    (erase T Mb h) =
  dmargin (tw_pair (erase T Mb))
    (completed_run (resolve (shadow_game T Mb decode C anchor enc prp cap p q true b) o x) h).
Proof.
move=> ho.
have hf := erase_original prp cap p q b o x h ho.
fmap_invert ho.
- case: x => t m in hf *.
  rewrite /STCRP_option_strong_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_query.
- case: x in hf *.
  rewrite /STCRP_option_strong_rom /shadow_game /resolve /= coerce_kleisliE /flush in hf *.
  exact: hf.
- case: x => j [m ctr] in hf *.
  rewrite /STCRP_option_strong_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: erase_check.
- case: x => t m in hf *.
  rewrite /STCRP_option_strong_rom /shadow_game /resolve /= coerce_kleisliE in hf *.
  rewrite coerce_kleisliE.
  rewrite !completed_assert in hf *.
  case: (C t) in hf * => /=; first by rewrite dmarginE dlet_unit_ext.
  case: (get_heap h tcr_rev_loc); exact: hf.
- rewrite /STCRP_option_strong_rom /shadow_game /resolve /= coerce_kleisliE.
  rewrite coerce_kleisliE.
  exact: (grind_erasure.erase_hash T (row_input T) decode q h x).
Qed.

Lemma erase_adaptive prp cap p q b (L : Locations)
    (sepL : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) h :
  completed_run (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
    (erase T Mb h) =
  dmargin (tw_pair (erase T Mb))
    (completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true b)) h).
Proof.
have hn l : fhas L l -> l.1 \notin ghost_ids T Mb.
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
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c)
    h (E : pred A) :
  \P_[Pr_code (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
    (erase T Mb h)]
    [pred out | E out.1] =
  \P_[Pr_code (code_link c (shadow_game T Mb decode C anchor enc prp cap p q true b)) h]
    [pred out | E out.1].
Proof.
rewrite -[LHS]completed_run_event -[RHS]completed_run_event.
rewrite (erase_adaptive prp cap p q b L sepL c vc h) pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

End Erasure.
