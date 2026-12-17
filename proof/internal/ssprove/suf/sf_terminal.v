(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_terminal

    Couple the logged checker and the routed candidate at the terminal
    call. Both sides see the same two logs. When freshness fails, only
    the full checker performs its final lookup and both verdicts are
    false. A successful parse always selects the stateful route. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical shape scheme.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.split
  router.stateful router.stateful_sim router.stateful_bound guard.router_stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games sf_router.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_done : precond :=
  fun h => heap_ignore shrincs_stateful_sim_private h /\ shrincs_stateful_sim_done h.

Definition sf_lookup_ready : precond :=
  fun h => sf_done h /\ shrincs_stateful_sim_rom h.

Definition sf_finish_left (pk : bytes 48) (candidate : shrincs_message × shrincs_signature)
    (fresh : bool) : raw_code 'bool :=
  if fxmss_sf_message_valid candidate.1 then
    md ← path_rom.optional_lookup (shrincs_rom_scheme false)
      (fxmss_sf_verify_query pk candidate.1 candidate.2) ;;
    ret (shrincs_verify_finish pk candidate.1 candidate.2 md && fresh &&
      (shrincs_stateless_route candidate.2 == false))
  else ret false.

Definition sf_finish_right (pp root partner : bytes 16)
    (candidate : shrincs_message × shrincs_signature) (fresh : bool) :
    raw_code 'bool :=
  if fxmss_sf_message_valid candidate.1 then
    match shrincs_sf_parse (if fresh && isSome (shrincs_sf_parse candidate.2)
                            then candidate.2 else [::]) with
    | Some (h,r,i,fsig) =>
        md ← shrincs_fxmss_lookup shrincs_fxmss_sha256
          (r, ((pp,root), ((h,i),
            shrincs_sf_bound_message candidate.1.2 candidate.1.1 partner))) ;;
        ret (shrincs_fxmss_verify shrincs_fxmss_sha256 pp root (h,i) fsig md &&
          true && true && true)
    | None => ret false
    end
  else ret false.

Lemma sf_finish_couple pk candidate fresh :
  ⊢ ⦃ fun '(s0,s1) => sf_lookup_ready (s0,s1) ⦄
    sf_finish_left pk candidate fresh ≈
    sf_finish_right (slice pk 0 16) (slice pk 32 16) (slice pk 16 16)
      candidate fresh
    ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ sf_done (s0,s1) ⦄.
Proof.
  rewrite /sf_finish_left /sf_finish_right.
  case hv: (fxmss_sf_message_valid candidate.1); last first.
  { apply: r_ret.
    by move=> h0 h1 [hi _]. }
  rewrite /fxmss_sf_verify_query /path_rom.optional_lookup.
  case hp: (shrincs_sf_parse candidate.2) => [[[[height random] index] fsig]|].
  - rewrite (shrincs_stateful_parse_route _ _ hp).
    cbn [isSome].
    case: fresh.
    + (* The accepted route looks up the very same encoded input. *)
      cbn [andb].
      rewrite hp bind_assoc.
      cbn [bind].
      set x := (random,((slice pk 0 16,slice pk 32 16),((height,index),
        shrincs_sf_bound_message candidate.1.2 candidate.1.1 (slice pk 16 16)))) :
        shrincs_fxmss_hmsg_input.
      have hx : fxmss_sf_hash_valid (shrincs_fxmss_rom_hash_encode x).
      { apply: shrincs_fxmss_rom_hash_encode_valid.
        exact: shrincs_fxmss_rom_bound_message_valid hv. }
      have hc := shrincs_stateful_terminal_rom_lookup _ hx.
      rewrite /shrincs_fxmss_rom_internal_query shrincs_fxmss_rom_hash_encodeK in hc.
      eapply r_bind; first exact hc.
      move=> md0 md1.
      apply: r_ret.
      move=> s0 s1 [<- hi].
      split; last exact hi.
      have he := shrincs_fxmss_rom_internal_verify pk candidate.1 candidate.2 md0.
      rewrite hv hp in he.
      change (shrincs_sf_verify_with_digest candidate.1.2 candidate.2 candidate.1.1 pk md0 =
        shrincs_fxmss_verify shrincs_fxmss_sha256 (slice pk 0 16) (slice pk 32 16)
          (height,index) fsig md0) in he.
      rewrite /shrincs_verify_finish he.
      by case: shrincs_fxmss_verify.
    + (* The empty replacement signature avoids the lookup on the right. *)
      rewrite bind_assoc.
      cbn [bind shrincs_sf_parse andb].
      lazymatch goal with |- ⊢ ⦃ _ ⦄ ?c ≈ _ ⦃ _ ⦄ =>
            have hzero : c =
              (md ← path_rom.shared_lookup (shrincs_rom_scheme false)
                (random,((slice pk 0 16,slice pk 32 16),
                 ((BinInt.Z.to_nat (wunsigned height),BinInt.Z.to_nat (wunsigned index)),
                   shrincs_sf_bound_message candidate.1.2 candidate.1.1 (slice pk 16 16)))) ;;
               ret false) end.
      { apply: bind_cong; first reflexivity.
      apply: functional_extensionality => md.
      by case: shrincs_verify_finish.
      } rewrite hzero.
      eapply rpre_weaken_rule; first exact: shrincs_stateful_terminal_lookup_discard.
      by move=> s0 s1 [hi _].
  - (* With no SF parse, direct verification could only win on SL. *)
    cbn [bind isSome].
    rewrite andbF.
    cbn [shrincs_sf_parse].
    apply: r_ret.
    move=> h0 h1 [hi _].
    split; last exact hi.
    rewrite /shrincs_verify_finish /shrincs_stateless_route.
    case: candidate.2 => [|indicator rest]; first reflexivity.
    by case: (indicator == uint U8 FXMSS_HEIGHT); rewrite ?andbF.
Qed.

Lemma sf_left_step accept candidate h table kp pk sp n :
  get_heap h shrincs_prf_st_loc = Some (table,(kp,(pk,(sp,n)))) ->
  get_heap h path_rom.ps_done_loc = false ->
  Pr_code (shrincs_logged_forge accept (Some false) true candidate) h =
    Pr_code (sf_finish_left pk candidate
      (accept (get_heap h shrincs_prf_log_loc) (get_heap h shrincs_returned_loc)
        candidate)) (set_heap h path_rom.ps_done_loc true).
Proof.
  move=> hs hd.
  rewrite /shrincs_logged_forge /shrincs_logged_check /shrincs_logged_tail
    Pr_code_get hs.
  cbn [bind assertD isSome fst snd].
  rewrite Pr_code_get hd.
  cbn [negb assertD bind].
  rewrite Pr_code_put !Pr_code_get !get_set_heap_neq //.
  rewrite /sf_finish_left.
  case: (fxmss_sf_message_valid candidate.1); last reflexivity.
  fold @bind.
  by rewrite bind_assoc.
Qed.

Lemma sf_right_step accept candidate Q h sl pk pp partner root sp :
  get_heap h shrincs_stateful_st_loc = Some (sl,pk) ->
  get_heap h shrincs_fxmss_st_loc = Some ((pp,partner,root),sp) ->
  get_heap h shrincs_stateful_done_loc = false ->
  get_heap h shrincs_fxmss_done_loc = false ->
  Pr_code (code_link (sf_router_forge accept candidate)
    (sf_randomized shrincs_fxmss_sha256 Q sf_forwarded)) h =
  Pr_code (sf_finish_right pp root (slice pk 16 16) candidate
    (accept (get_heap h shrincs_stateful_log_loc) (get_heap h shrincs_returned_loc)
      candidate))
    (set_heap (set_heap h shrincs_stateful_done_loc true) shrincs_fxmss_done_loc true).
Proof.
  move=> hr hs hd hf.
  rewrite /sf_router_forge /terminal_measure /sf_candidate code_link_bind.
  cbn [code_link bind].
  rewrite Pr_code_get hr.
  cbn [isSome assertD bind code_link fst snd].
  rewrite Pr_code_get hd.
  cbn [negb assertD bind code_link].
  rewrite Pr_code_put !Pr_code_get !get_set_heap_neq //.
  rewrite bind_ret /sf_randomized sf_forgeE /sf_local_check /sf_check Pr_code_get.
  rewrite get_set_heap_neq // hs.
  cbn [isSome assertD bind fst snd].
  rewrite Pr_code_get get_set_heap_neq // hf.
  cbn [negb assertD bind].
  rewrite Pr_code_put !Pr_code_get /sf_finish_right.
  rewrite /shrincs_fxmss_message_valid shrincs_fxmss_rom_embed_message_valid.
  rewrite /shrincs_fxmss_bound_message shrincs_fxmss_rom_embed_message_bound.
  by case: (fxmss_sf_message_valid candidate.1).
Qed.

(** Evaluate the deterministic guards and flag updates before using the
    terminal lookup coupling. *)
Lemma sf_finish_at h0 h1 t0 t1 pk candidate fresh (c0 c1 : raw_code 'bool) :
  Pr_code c0 h0 = Pr_code (sf_finish_left pk candidate fresh) t0 ->
  Pr_code c1 h1 = Pr_code (sf_finish_right (slice pk 0 16) (slice pk 32 16)
    (slice pk 16 16) candidate fresh) t1 ->
  sf_lookup_ready (t0,t1) ->
  ⊢ ⦃ fun s => s.1 = h0 /\ s.2 = h1 ⦄ c0 ≈ c1
    ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ sf_done (s0,s1) ⦄.
Proof.
  move=> he0 he1 hi.
  eapply r_pr_code_rhs_state with (pre' := fun s => s.1 = h0 /\ s.2 = t1)
    (f := fun _ => t1).
  - by move=> s0 s1 [_ /= ->]; exact he1.
  - by move=> s0 s1 [hh _].
  - apply: rsymmetry.
    eapply r_pr_code_rhs_state with (pre' := fun s => s.1 = t1 /\ s.2 = t0)
      (f := fun _ => t0).
    + by move=> s1 s0 [/= -> _]; exact he0.
    + by move=> s1 s0 [_ hh].
    + apply: rsymmetry.
      eapply rpre_weaken_rule; first exact: (sf_finish_couple pk candidate fresh).
      by move=> s0 s1 [/= -> ->].
Qed.

Definition sf_set_done h :=
  set_heap (set_heap h shrincs_stateful_done_loc true) shrincs_fxmss_done_loc true.

Lemma sf_terminal_ready s0 s1 :
  heap_ignore shrincs_stateful_sim_private (s0,s1) ->
  shrincs_stateful_sim_rom (s0,s1) ->
  sf_lookup_ready (set_heap s0 path_rom.ps_done_loc true, sf_set_done s1).
Proof.
  move=> hi hrom.
  rewrite /sf_lookup_ready /sf_done /sf_set_done.
  split.
  - split.
    + apply: heap_ignore_set_l; first
        by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
          /shrincs_prf_locations !domm_set !in_fset1U eqxx ?orbT.
      do 2 (apply: heap_ignore_set_r; first
        by rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU
          /shrincs_stateful_locations /shrincs_fxmss_locs !domm_set !in_fset1U eqxx ?orbT).
      exact hi.
    + rewrite /shrincs_stateful_sim_done /shrincs_stateful_sim_flags
        /rel_app /get_side.
      cbn [fst snd].
      by rewrite !get_set_heap_eq get_set_heap_neq // get_set_heap_eq.
  - move: hrom.
    rewrite /shrincs_stateful_sim_rom /rel_app /get_side.
    cbn [fst snd].
    by rewrite !get_set_heap_neq.
Qed.

Lemma sf_router_forge_couple accept Q candidate :
  ⊢ ⦃ fun '(s0,s1) => heap_ignore shrincs_stateful_sim_private (s0,s1) /\
      shrincs_stateful_sim_live (s0,s1) ⦄
    shrincs_logged_forge accept (Some false) true candidate ≈
    code_link (sf_router_forge accept candidate)
      (sf_randomized shrincs_fxmss_sha256 Q sf_forwarded)
    ⦃ fun '(v0,s0) '(v1,s1) => v0 = v1 /\ sf_done (s0,s1) ⦄.
Proof.
  apply rpre_hypothesis_rule => s0 s1 [hi hl].
  have [[[[[[hk hlogs] _] _] hf] hr] _] := hl.
  rewrite /shrincs_stateful_sim_keys /shrincs_stateful_sim_flags
    /shrincs_stateful_sim_logs /rel_app /get_side in hk hf hlogs.
  have [hd [hd' hd'']] := hf.
  case h0: (get_heap s0 shrincs_prf_st_loc) => [[tab [kp [pk [sp n]]]]|] in hk;
    case h1: (get_heap s1 shrincs_stateful_st_loc) => [[sl rpk]|] in hk;
    case h2: (get_heap s1 shrincs_fxmss_st_loc) => [[[[pp partner] root] isp]|] in hk;
    try contradiction.
  - (* Generated keys agree on the seed and both roots. *)
    have [he [_ [_ [_ [hpp [hroot _]]]]]] := hk.
    subst rpk.
    have [hlog _] := hlogs.
    have ht := hi shrincs_returned_loc sf_returned_outside.
    apply: (sf_finish_at s0 s1 (set_heap s0 path_rom.ps_done_loc true)
      (sf_set_done s1) pk candidate
      (accept (get_heap s0 shrincs_prf_log_loc)
        (get_heap s0 shrincs_returned_loc) candidate)).
    + exact: sf_left_step h0 hd.
    + rewrite hpp hroot hlog ht.
      exact: sf_right_step h1 h2 hd' hd''.
    + exact: sf_terminal_ready hi hr.
  - (* Both terminal calls abort before generation. *)
    apply: shrincs_stateful_abort_couple.
    + move=> t0 t1 [/= -> _].
      rewrite /shrincs_logged_forge /shrincs_logged_check Pr_code_get h0.
      by rewrite /= Pr_code_sample dlet_null_ext Pr_code_fail.
    + move=> t0 t1 [_ /= ->].
      rewrite /sf_router_forge /terminal_measure /sf_candidate.
      cbn [bind code_link].
      by rewrite Pr_code_get h1 /= Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.
