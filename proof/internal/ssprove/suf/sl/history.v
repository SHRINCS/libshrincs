(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.history

    Provenance in the linked cover game. A cache entry alone would not
    suffice for strong freshness. We relate each ITSR query to an actual
    successful return through the outer SHRINCS router. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  games.canonical.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import shape bridge.model.
From Shrincs.internal.ssprove.shrincs Require Import prf.sampling prf.message prf.experiment
  router.split router.stateless router.stateless_oracles router.stateless_sign_sim
  router.stateless_forge router.stateless_forge_sim guard.path_rom.
From Shrincs.internal.ssprove.slh Require Import games bridge.table
  fors.forger_form fors.cover fors.cover_ideal fors.cover_hop fors.real_split
  sampling.filter.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.suf.sl Require Import router terminal provenance ladder.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition shrincs_sl_history h :=
  match get_heap h shrincs_prf_st_loc, get_heap h slh_state_loc with
  | Some st, Some (keys, pk) =>
      slh_itsr_returns keys pk
        (shrincs_sl_returns (slice st.2.2.1 32 16) (get_heap h shrincs_returned_loc))
        (get_heap h slh_itsr_log_loc)
  | _, _ => get_heap h slh_itsr_log_loc = [::]
  end.

Lemma shrincs_sl_history_nil h :
  get_heap h slh_itsr_log_loc = [::] -> shrincs_sl_history h.
Proof.
  rewrite /shrincs_sl_history => ->.
  case: (get_heap _ shrincs_prf_st_loc) => [st|] //.
  case: (get_heap _ slh_state_loc) => [[keys pk]|] //.
Qed.

Definition shrincs_sl_outside (l : Location) :=
  [/\ l.1 != shrincs_prf_st_loc.1, l.1 != shrincs_returned_loc.1,
      l.1 != slh_state_loc.1 & l.1 != slh_itsr_log_loc.1].

Lemma shrincs_sl_history_put h (l : Location) (v : l) :
  shrincs_sl_outside l ->
  shrincs_sl_history h -> shrincs_sl_history (set_heap h l v).
Proof.
  move=> [hs hr hk hi].
  by rewrite /shrincs_sl_history !get_set_heap_neq // eq_sym.
Qed.

Lemma shrincs_sl_frame (L : Locations) {A : choiceType} (c : raw_code A) :
  (forall l : Location, fhas L l -> shrincs_sl_outside l) ->
  ValidCode L [interface] c -> preserves_state shrincs_sl_history c.
Proof.
  move=> hn vc.
  rewrite -(code_link_scheme L A c emptym vc).
  apply: preserves_state_link vc _ _.
  - move=> l v hl h. exact: shrincs_sl_history_put (hn l hl).
  - by move=> o /fhas_empty.
Qed.

Lemma shrincs_sl_read (L : Locations) {A : choiceType} (c : raw_code A)
    (l : Location) h out :
  (forall k : Location, fhas L k -> k.1 != l.1) ->
  ValidCode L [interface] c ->
  out \in dinsupp (Pr_code c h) -> get_heap out.2 l = get_heap h l.
Proof.
  move=> hn vc.
  suff hp : preserves_state (fun h' => get_heap h' l = get_heap h l) c.
  { exact: hp h erefl out. }
  rewrite -(code_link_scheme L A c emptym vc).
  apply: preserves_state_link vc _ _.
  - move=> k v hk h'.
    by rewrite get_set_heap_neq // eq_sym (hn k hk).
  - by move=> o /fhas_empty.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Key generation and the stateful branch *)

Lemma shrincs_sl_history_gen hedged q_s sp :
  preserves_state shrincs_sl_history
    (code_link (shrincs_stateless_gen_body sp) (slh_strong_cover hedged q_s)).
Proof.
  move=> h hh out ho.
  case hs: (get_heap h shrincs_prf_st_loc) => [st|].
  - move: ho.
    rewrite /shrincs_stateless_gen_body code_link_assertD.
    case: (shrincs_setup_valid sp); last
      by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
    rewrite Pr_code_get hs.
    fold @code_link. rewrite code_link_assertD.
    by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  - rewrite /shrincs_sl_history hs in hh.
    apply: shrincs_sl_history_nil.
    rewrite -hh.
    notypeclasses refine (@shrincs_sl_read [fmap shrincs_prf_st_loc; path_rom.ps_done_loc; slh_state_loc; slh_done_loc]
      (bytes 48) (code_link (shrincs_stateless_gen_body sp) (slh_strong_cover hedged q_s))
      slh_itsr_log_loc h out _ _ ho).
    + clear ho. by move=> l hl; fmap_invert hl.
    + clear ho. apply: (valid_code_link_pt _ _
        [interface [ slh_GEN ] : { 'unit ~> slh_public_key }]).
      * rewrite /shrincs_stateless_gen_body /shrincs_prf_sample_table.
        ssprove_valid.
        exact: sample_seq_valid.
      * move=> o a ha. fmap_invert ha.
        have he : resolve (slh_strong_cover hedged q_s)
            (mkopsig slh_GEN 'unit slh_public_key) a = slh_gen_body.
        { by rewrite /slh_strong_cover /slh_cover_game /resolve /= coerce_kleisliE. }
        rewrite he.
        rewrite /slh_gen_body. ssprove_valid.
        exact: slh_sample_keys_valid.
Qed.

Lemma shrincs_sl_history_record cm answer :
  preserves_state shrincs_sl_history
    (record_return (shrincs_rom_scheme false) cm answer).
Proof.
  move=> h hh out.
  rewrite /record_return.
  case: answer => [sg|]; last by rewrite Pr_code_ret => /in_dunit ->.
  rewrite Pr_code_get Pr_code_put Pr_code_ret => /in_dunit ->.
  cbn [snd].
  rewrite /shrincs_sl_history get_set_heap_eq !get_set_heap_neq //.
  rewrite /shrincs_sl_history in hh.
  case: (get_heap h shrincs_prf_st_loc) hh => [st|] //.
  case: (get_heap h slh_state_loc) => [[keys pk]|] // hr.
  apply: slh_itsr_returns_subset hr.
  rewrite /shrincs_sl_returns /=.
  case: (shrincs_stateless_route sg) => //=.
  by move=> p hp; rewrite in_cons hp orbT.
Qed.

Lemma shrincs_sl_history_sf hedged q_s cm :
  preserves_state shrincs_sl_history
    (shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s (cm, false)).
Proof.
  move=> h hh out.
  rewrite /shrincs_prf_sign_body Pr_code_get.
  case hs: (get_heap h shrincs_prf_st_loc) => [[table [kp [pk [sp next]]]]|];
    last by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  rewrite Pr_code_get.
  case: (get_heap h path_rom.ps_done_loc); first
    by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  rewrite Pr_code_get.
  case: (get_heap h path_rom.ps_scnt_loc < q_s); last
    by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  rewrite Pr_code_put Pr_code_get Pr_code_put.
  have hp := shrincs_sl_history_put _ shrincs_prf_log_loc
    (cm :: get_heap (set_heap h path_rom.ps_scnt_loc
      (get_heap h path_rom.ps_scnt_loc).+1) shrincs_prf_log_loc)
    (ltac:(by split)) (shrincs_sl_history_put h path_rom.ps_scnt_loc
      (get_heap h path_rom.ps_scnt_loc).+1 (ltac:(by split)) hh).
  cbn [fst snd].
  case: (fxmss_sf_message_valid cm); last by rewrite Pr_code_ret => /in_dunit ->.
  cbn [getSome].
  case: (shrincs_fxmss_select_leaf _ _ _) => [a|];
    last by rewrite Pr_code_ret => /in_dunit ->.
  rewrite Pr_code_put.
  apply: (shrincs_sl_frame
    [fmap shrincs_prf_randomizers_loc; shrincs_prf_rom_loc]).
  - move=> l hl. by fmap_invert hl; split.
  - rewrite /shrincs_prf_randomizer /path_rom.shared_lookup. ssprove_valid.
  - rewrite /shrincs_sl_history get_set_heap_eq !get_set_heap_neq //.
    by rewrite /shrincs_sl_history hs in hh.
Qed.

(* ------------------------------------------------------------------ *)
(** ** A stateless response is recorded with its format byte *)

Lemma shrincs_sl_cover_outside (k : Location) :
  fhas slh_cover_locations k ->
  k.1 != shrincs_prf_st_loc.1 /\ k.1 != shrincs_returned_loc.1.
Proof.
  move=> hk.
  have hd : fseparate slh_cover_locations [fmap shrincs_prf_st_loc; shrincs_returned_loc].
  { fmap_solve. }
  have hn := notin_has_separate _ _ _ hk hd.
  by rewrite domm_mkfmap !inE /= negb_or in hn; case/andP: hn.
Qed.

Lemma shrincs_sl_record_component h st hedged q_s cm :
  get_heap h shrincs_prf_st_loc = Some st ->
  shrincs_sl_history h ->
  forall out, out \in dinsupp (Pr_code
    (ans ← slh_sign_with (slh_cover_fresh q_s) hedged q_s
       (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) cm) ;;
     record_return (shrincs_rom_scheme false) cm
       (omap (fun sg => uint U8 FXMSS_HEIGHT :: sg) ans)) h) ->
    shrincs_sl_history out.2.
Proof.
  move=> hs hh out.
  rewrite Pr_code_bind => /dinsupp_dlet [[ans h'] ha].
  case hk: (get_heap h slh_state_loc) => [[keys pk]|]; last first.
  { by move: ha; rewrite /slh_sign_with Pr_code_get hk Pr_code_fail in_dinsupp dnullE eqxx. }
  rewrite /shrincs_sl_history hs hk in hh.
  have [hst hret] := slh_cover_sign_returns _ _ _ _ _ _ _ _ hk hh ha.
  have hv : ValidCode slh_cover_locations [interface]
      (slh_sign_with (slh_cover_fresh q_s) hedged q_s
        (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) cm)).
  { rewrite /slh_sign_with /slh_cover_fresh. ssprove_valid. }
  have hs' := shrincs_sl_read _ _ shrincs_prf_st_loc _ _
    (fun k hk => (shrincs_sl_cover_outside k hk).1) hv ha.
  have hr' := shrincs_sl_read _ _ shrincs_returned_loc _ _
    (fun k hk => (shrincs_sl_cover_outside k hk).2) hv ha.
  cbn [fst snd] in hst, hret, hs', hr'.
  rewrite -in_dinsupp /record_return.
  clear ha. case: ans hret => [sg|] hr.
  - rewrite Pr_code_get Pr_code_put Pr_code_ret => /in_dunit ->.
    cbn [snd].
    rewrite /shrincs_sl_history get_set_heap_eq !get_set_heap_neq //
      hs' hs hst hr' shrincs_sl_returns_cons.
    exact hr.
  - rewrite Pr_code_ret => /in_dunit ->.
    by rewrite /shrincs_sl_history /= hs' hs hst hr'.
Qed.
