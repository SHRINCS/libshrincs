(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sl.terminal

    Couple the logged checker to a single SLH check. The transcript
    predicate is evaluated in the router. The backend accepts a signed
    message when the remaining verification and filter succeed. *)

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

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
From Shrincs.internal.ssprove.suf.sl Require Import router.

Lemma r_shrincs_sl_terminal q_s st log cm signature md (fresh : bool) :
  (shrincs_stateless_route signature -> md = None) ->
  let verdict := fxmss_sf_message_valid cm &&
    shrincs_verify_finish st.2.2.1 cm signature md && fresh in
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_check_inv q_s st log (s0,s1) ⦄
    ret (verdict && shrincs_stateless_route signature) ≈
    slh_acc_check_body (slh_repeat_accept slh_k0)
      (shrincs_fxmss_rom_embed_message (slice st.2.2.1 32 16) cm,
       if verdict && shrincs_stateless_route signature then behead signature else [::])
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
  move=> hmd verdict.
  apply rpre_hypothesis_rule => s0 s1 [[[[hc hst] hlog] hd] hsd].
  cbv beta iota delta [rem_inv get_side fst snd] in hst, hlog, hd, hsd.
  have hs := proj2 (proj1 (proj1 (proj1 hc))).
  cbv beta iota delta [rel_app get_side fst snd] in hs.
  rewrite hst in hs.
  case hlocal: (get_heap s1 shrincs_prf_st_loc) hs => [local|] hs;
    last by case: (get_heap s1 slh_state_loc) hs.
  case hcomponent: (get_heap s1 slh_state_loc) hs => [[keys pk]|] hs;
    last contradiction.
  case: hs => he hp hk hsf.
  rewrite /slh_acc_check_body.
  cbn [bind].
  eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0=s0 /\ t1=s1);
    last by move=> t0 t1.
  eapply (r_get_rhs_known slh_state_loc (Some (keys,pk))
    (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
  cbn [isSome getSome assertD bind fst snd].
  eapply (r_get_rhs_known slh_done_loc false
    (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
  cbn [negb assertD bind].
  eapply (r_get_rhs_known slh_log_loc (get_heap s1 slh_log_loc)
    (fun '(t0,t1) => t0=s0 /\ t1=s1)); first by move=> t0 t1 [_ ->].
  match goal with |- ⊢ ⦃ ?pre ⦄ _ ≈ _ ⦃ _ ⦄ =>
    eapply (@r_put_rhs 'bool 'bool _ _ _ _ pre) end.
  apply r_ret.
  move=> t0 t1 [u1 [[-> ->] ->]].
  split.
  - rewrite hp.
    cbn [fst snd].
    rewrite /slh_repeat_accept /slh_accept /slh_k0 in_nil andbT andbT.
    case hv: (verdict && shrincs_stateless_route signature); last
      by rewrite shrincs_stateless_empty_verify andbF.
    move/andP: hv => [hv hr].
    move/andP: hv => [/andP [hm hv] _].
    rewrite (hmd hr) (shrincs_stateless_verify _ _ _ hr) hm in hv.
    by rewrite (shrincs_stateless_message_valid _ _ hm) hv.
  - case: hc => [[[[hi hs] hr] hl] hcount].
    have hi' : heap_ignore shrincs_stateless_private (s0,set_heap s1 slh_done_loc true).
    {
      apply: heap_ignore_set_r;
        first by rewrite /shrincs_stateless_private !domm_set !in_fset1U /=.
      exact hi.
    }
    cbv beta iota delta [shrincs_stateless_inv shrincs_stateless_core_inv
      rel_app get_side fst snd inv_conj].
    cbv beta iota delta [rel_app get_side fst snd] in hs, hr, hl, hcount.
    repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first reflexivity].
    exact (conj (conj (conj (conj (conj hi' hs) hr) hl) hcount) hd).
Qed.

Lemma shrincs_sl_candidate_link accept c p :
  code_link (shrincs_sl_candidate accept c) p = shrincs_sl_candidate accept c.
Proof.
  apply: (code_link_scheme shrincs_sl_locs).
  unfold shrincs_sl_candidate, shrincs_logged_tail, path_rom.optional_lookup,
    path_rom.shared_lookup.
  ssprove_valid.
Qed.

Lemma shrincs_sl_check_link acc hedged q_s c :
  resolve (slh_acc_game acc hedged q_s)
    (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) c =
  slh_acc_check_body acc c.
Proof. by rewrite /slh_acc_game /resolve /= coerce_kleisliE. Qed.

(** Synchronize the shared lookups even on the rejected route. *)
Lemma r_shrincs_sl_forge accept hedged q_s candidate :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateless_inv q_s 0 (s0,s1) ⦄
    shrincs_logged_forge accept (Some true) true candidate ≈
    code_link (slh_measure (shrincs_sl_candidate accept candidate))
      (slh_acc_game (slh_repeat_accept slh_k0) hedged q_s)
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ shrincs_stateless_inv q_s 0 (s0,s1) ⦄.
Proof.
  rewrite slh_measure_link shrincs_sl_candidate_link.
  have hc := functional_extensionality _ _
    (shrincs_sl_check_link (slh_repeat_accept slh_k0) hedged q_s).
  rewrite hc.
  rewrite /shrincs_logged_forge /shrincs_logged_check /shrincs_sl_candidate
    /shrincs_logged_tail /getSome.
  cbn [bind].
  eapply r_get_remember_lhs => p.
  eapply r_get_remember_rhs => t.
  eapply (r_fact (omap shrincs_prf_pk p = omap shrincs_prf_pk t)).
  { move=> s0 s1 [[hi h0] h1].
    rewrite -h0 -h1.
    have hs := proj2 (proj1 (proj1 (proj1 (proj1 hi)))).
    cbv beta iota delta [rel_app get_side fst snd] in hs.
    cbv beta iota delta [get_side fst snd].
    case: (get_heap s0 shrincs_prf_st_loc) hs => [a|];
      case: (get_heap s1 shrincs_prf_st_loc) => [b|];
      case: (get_heap s1 slh_state_loc) => [[k pk]|] //.
    move=> [he _ _ _].
    by change (Some a.2.2.1 = Some b.2.2.1); rewrite he. }
  move=> he.
  case: p t he => [st|] [st'|] he; try discriminate; last first.
  { cbn [negb isSome assertD bind].
    eapply r_transL; first exact: r_fail_bind_rhs.
    exact: r_fail_bind_rhs. }
  have hpk : st.2.2.1 = st'.2.2.1 by case: he.
  cbn [assertD bind].
  rewrite -hpk.
  eapply r_get_sync_inv.
  { move=> s0 s1 [[[[[[[hi _] _] _] _] _] _] _].
    apply: hi. fmap_solve. }
  case.
  { cbn [negb isSome assertD bind].
    eapply r_transL; first exact: r_fail_bind_rhs.
    exact: r_fail_bind_rhs. }
  cbn [negb assertD bind].
  eapply r_put_sync_inv with (pre' := fun '(s0,s1) =>
    shrincs_stateless_check_inv q_s st (get_heap s0 shrincs_prf_log_loc) (s0,s1)).
  { move=> s0 s1 [[[hi h0] _] [hd _]].
    rewrite get_set_heap_neq; first reflexivity.
    exact: shrincs_stateless_check_begin hi h0 erefl hd. }
  eapply r_get_sync_inv.
  { move=> s0 s1 [[[[[[[[hi _] _] _] _] _] _] _] _].
    apply: hi. fmap_solve. }
  move=> log.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) =>
    shrincs_stateless_check_inv q_s st log (s0,s1)).
  2: by move=> s0 s1 [hi [<- _]].
  eapply r_get_sync_pre.
  { move=> s0 s1 [[[[[[[[hi _] _] _] _] _] _] _] _].
    apply: hi. fmap_solve. }
  move=> returned.
  have ht := @r_shrincs_sl_terminal q_s st log candidate.1 candidate.2.
  case hv: (fxmss_sf_message_valid candidate.1).
  - rewrite !bind_assoc.
    case hq: (fxmss_sf_verify_query st.2.2.1 candidate.1 candidate.2) => [x|].
    + rewrite /path_rom.optional_lookup !bind_assoc.
      fold (@bind).
      rewrite !bind_assoc.
      eapply r_bind; first exact: r_shrincs_stateless_check_rom.
      move=> md0 md1.
      cbn [bind].
      apply rpre_hypothesis_rule => t0 t1 [-> hi].
      eapply rpre_weaken_rule with (pre := fun '(u0,u1) =>
        shrincs_stateless_check_inv q_s st log (u0,u1)).
      2: by move=> u0 u1 [/= -> ->].
      have hmd : shrincs_stateless_route candidate.2 -> Some md1 = None.
      { move=> hr.
        case: candidate.2 hq hr => [|indicator rest] hq hr; first discriminate.
        move/eqP: hr => hind.
        subst indicator.
        by rewrite shrincs_stateless_verify_query in hq. }
      have h := ht (Some md1) (accept log returned candidate) hmd.
      rewrite hv andTb in h.
      rewrite eqb_id.
      exact h.
    + rewrite /path_rom.optional_lookup.
      cbn [bind].
      rewrite eqb_id.
      have h := ht None (accept log returned candidate) (fun _ => erefl).
      by rewrite hv andTb in h.
  - cbn [bind andb].
    have h := ht None (accept log returned candidate) (fun _ => erefl).
    by rewrite hv !andFb in h.
Qed.
