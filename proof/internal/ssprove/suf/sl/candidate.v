(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.candidate

    At the final call, the retained format byte and SAME test exclude a
    returned component signature. The empty signature on the refused
    branch can never reach the FORS event. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import bridge.model.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment
  router.split router.stateless router.stateless_oracles router.stateless_sign_sim
  router.stateless_forge router.stateless_forge_sim guard.path_rom.
From Shrincs.internal.ssprove.slh Require Import games bridge.table
  fors.forger_form fors.cover fors.cover_ideal fors.cover_hop fors.real_split
  sampling.filter.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

From Shrincs.internal.ssprove.slh Require Import fors.sim_final.
From Shrincs.internal.ssprove.suf.sl Require Import router terminal canonical provenance
  ladder cases history prefix picked cover_bound.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.


Local Opaque slh_model_root slh_model_sign slh_dsa_verify.

Lemma shrincs_sl_tail_fresh accept c pk h out :
  out \in dinsupp (Pr_code (shrincs_logged_tail accept c pk) h) ->
  [/\ get_heap out.2 slh_state_loc = get_heap h slh_state_loc,
     get_heap out.2 slh_itsr_log_loc = get_heap h slh_itsr_log_loc &
     out.1 -> accept (get_heap h shrincs_prf_log_loc) (get_heap h shrincs_returned_loc) c].
Proof.
  rewrite /shrincs_logged_tail Pr_code_get.
  case: (get_heap h path_rom.ps_done_loc); first
    by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  rewrite Pr_code_put !Pr_code_get !get_set_heap_neq //.
  case: (fxmss_sf_message_valid c.1); last first.
  { rewrite Pr_code_ret => /in_dunit ->.
    by rewrite /= !get_set_heap_neq. }
  rewrite Pr_code_bind => /dinsupp_dlet [[md h'] hm].
  rewrite -in_dinsupp Pr_code_ret => /in_dunit ->.
  have hv : ValidCode [fmap shrincs_prf_rom_loc] [interface]
      (path_rom.optional_lookup (shrincs_rom_scheme false)
        (fxmss_sf_verify_query pk c.1 c.2)).
  { rewrite /path_rom.optional_lookup /path_rom.shared_lookup. ssprove_valid. }
  have hs := shrincs_sl_read [fmap shrincs_prf_rom_loc] _ slh_state_loc _ _
    (ltac:(by move=> k hk; fmap_invert hk)) hv hm.
  have hi := shrincs_sl_read [fmap shrincs_prf_rom_loc] _ slh_itsr_log_loc _ _
    (ltac:(by move=> k hk; fmap_invert hk)) hv hm.
  cbn [fst snd] in hs, hi.
  cbn [fst snd].
  rewrite hs hi !get_set_heap_neq //.
  by split => // /andP [_].
Qed.

Lemma shrincs_sl_candidate_pair hedged c h q :
  shrincs_sl_history h ->
  q \in dinsupp (Pr_code
    (shrincs_sl_candidate (same_fresh (shrincs_rom_scheme hedged)) c) h) ->
  cover_event slh_strong_acc q.1 q.2 -> slh_cover_pair q.1 q.2.
Proof.
  move=> hh.
  rewrite /shrincs_sl_candidate Pr_code_get.
  case hs: (get_heap h shrincs_prf_st_loc) => [st|]; last
    by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  cbn [assertD getSome].
  rewrite Pr_code_bind => /dinsupp_dlet [[verdict h'] hv].
  rewrite -in_dinsupp Pr_code_ret => /in_dunit ->.
  have [hk hi hf] := shrincs_sl_tail_fresh _ _ _ _ _ hv.
  cbn [fst snd] in hk, hi, hf.
  rewrite /cover_event /slh_check_pair /slh_cover_pair.
  cbn [fst snd].
  rewrite hk hi.
  case ht: (get_heap h slh_state_loc) => [[keys pk]|] //.
  case: (~~ get_heap h' slh_done_loc && _) => //.
  move=> /andP [ha _].
  cbn [fst snd] in ha.
  case hb: (verdict && shrincs_stateless_route c.2) ha => ha; last first.
  { move: ha. rewrite /slh_strong_acc /slh_repeat_accept /slh_accept.
    by cbn [fst snd]; rewrite shrincs_stateless_empty_verify !andbF. }
  have /andP [hv' hr] := hb.
  have hn := shrincs_sl_forwarded_fresh hedged (slice st.2.2.1 32 16)
    (get_heap h shrincs_prf_log_loc) (get_heap h shrincs_returned_loc)
    c.1 c.2 hr (ltac:(rewrite -surjective_pairing; exact: hf hv')).
  rewrite /shrincs_sl_history hs ht in hh.
  move=> hroot.
  exact (slh_strong_pair (keys, pk) _ _ _ _ hroot ha hh hn).
Qed.

Definition shrincs_sl_router hedged q_s q_h :=
  shrincs_R_logged_stateless (same_fresh (shrincs_rom_scheme hedged)) hedged q_s q_h.

Definition shrincs_sl_routed hedged q_s q_h c :=
  shrincs_sl_code c (shrincs_sl_router hedged q_s q_h)
    (shrincs_sl_candidate (same_fresh (shrincs_rom_scheme hedged))).

Lemma shrincs_sl_support hedged q_s q_h L c
    (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c)
    (ho : forall l : Location, fhas L l -> shrincs_sl_outside l) :
  slh_pair_support hedged q_s (shrincs_sl_routed hedged q_s q_h c).
Proof.
  move=> q.
  rewrite /shrincs_sl_routed /shrincs_sl_code code_link_bind code_link_assoc
    Pr_code_bind => /dinsupp_dlet [[cand h] hc].
  have he : shrincs_sl_history empty_heap.
  { apply: shrincs_sl_history_nil. exact: get_empty_heap. }
  have hh := shrincs_sl_history_prefix hedged q_s q_h L c vc ho
    (same_fresh (shrincs_rom_scheme hedged)) empty_heap he (cand, h) hc.
  rewrite -in_dinsupp shrincs_sl_candidate_link.
  exact: shrincs_sl_candidate_pair hh.
Qed.
