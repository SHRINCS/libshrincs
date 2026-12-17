(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_router

    The EU router simulates the other signing path locally. Extend it
    with the successful returns on both paths and forward a parseable
    stateful candidate only when the full transcript predicate accepts.
    A refused candidate still triggers the terminal call, using an empty
    signature which cannot parse. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games instance
  bridge.model bridge.adapter bound.canonical shape scheme.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.split
  router.stateful router.stateful_sim router.stateful_bound guard.router_stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games.
From Shrincs.internal.ssprove.slh Require Import fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation Order.POrderTheory Num.Theory GRing.Theory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_candidate (accept : shrincs_freshness)
    (candidate : shrincs_message × shrincs_signature) :
    raw_code (shrincs_fxmss_message × shrincs_fxmss_bytes) :=
  st ← getSome shrincs_stateful_st_loc ;;
  done ← get shrincs_stateful_done_loc ;;
  #assert ~~ done ;;
  #put shrincs_stateful_done_loc := true ;;
  log ← get shrincs_stateful_log_loc ;;
  returned ← get shrincs_returned_loc ;;
  let cm := shrincs_fxmss_rom_embed_message (slice st.2 16 16) candidate.1 in
  ret (cm, if fxmss_sf_message_valid candidate.1 &&
    accept log returned candidate && isSome (shrincs_sf_parse candidate.2)
    then candidate.2 else [::]).

Definition sf_router_forge accept candidate : raw_code 'bool :=
  terminal_measure (shrincs_fxmss_message × shrincs_fxmss_bytes)
    shrincs_fxmss_op_forge (sf_candidate accept candidate).

Definition sf_router_sign hedged q_s (q : shrincs_message × 'bool) :=
  answer ← shrincs_stateful_sign_body hedged q_s q ;;
  record_return (shrincs_rom_scheme false) q.1 answer.

Lemma sf_gen_prefix sp :
  ValidCode shrincs_stateful_locations I_forge_prefix (shrincs_stateful_gen_body sp).
Proof.
  rewrite /shrincs_stateful_gen_body.
  ssprove_valid.
  exact: shrincs_stateful_uniform_keys_valid.
Qed.

Lemma sf_sign_prefix hedged q_s q :
  ValidCode shrincs_stateful_locations I_forge_prefix
    (shrincs_stateful_sign_body hedged q_s q).
Proof.
  rewrite /shrincs_stateful_sign_body /shrincs_stateful_randomizer.
  ssprove_valid.
Qed.

Lemma sf_hash_prefix q_h x :
  ValidCode shrincs_stateful_locations I_forge_prefix (shrincs_stateful_hash_body q_h x).
Proof. rewrite /shrincs_stateful_hash_body; ssprove_valid. Qed.

Lemma sf_prefix_valid (T : choiceType) (c : raw_code T) :
  ValidCode shrincs_stateful_locations I_forge_prefix c ->
  ValidCode (shrincs_logged_locations shrincs_stateful_locations) I_forge c.
Proof.
  move=> hv.
  apply: valid_injectLocations (fsubmapUl _ _) _.
  exact: valid_injectMap forge_prefix_sub hv.
Qed.

Definition shrincs_R_logged_stateful (accept : shrincs_freshness)
    (hedged : bool) (q_s q_h : nat) : package I_forge shrincs_prf_interface.
Proof.
  notypeclasses refine [package shrincs_logged_locations shrincs_stateful_locations;
    [ path_rom.GEN ] : { shrincs_setup ~> bytes 48 } (sp) {
      shrincs_stateful_gen_body sp };
    [ path_rom.SIGN ] : { shrincs_message × 'bool ~> 'option shrincs_signature } (q) {
      sf_router_sign hedged q_s q };
    [ path_rom.HASH ] : { fxmss_sf_hash_input ~> 'option (bytes 32) } (x) {
      shrincs_stateful_hash_body q_h x };
    [ path_rom.FORGE ] : { shrincs_message × shrincs_signature ~> 'bool } (c) {
      sf_router_forge accept c }
  ].
  repeat eapply valid_package_cons.
  - exact: valid_empty_package.
  - move=> c.
    rewrite /sf_router_forge /terminal_measure /sf_candidate.
    ssprove_valid.
  - move=> x.
    exact: sf_prefix_valid (sf_hash_prefix q_h x).
  - move=> q.
    apply: valid_bind.
    + exact: sf_prefix_valid (sf_sign_prefix hedged q_s q).
    + move=> answer.
      rewrite /record_return.
      ssprove_valid.
  - move=> sp.
    exact: sf_prefix_valid (sf_gen_prefix sp).
Defined.

Section Resolve.
Context (accept : shrincs_freshness) (hedged : bool) (q_s q_h : nat).

Lemma sf_router_genE sp :
  resolve (shrincs_R_logged_stateful accept hedged q_s q_h)
    (mkopsig path_rom.GEN shrincs_setup (bytes 48)) sp =
  shrincs_stateful_gen_body sp.
Proof. by rewrite /shrincs_R_logged_stateful /resolve /= coerce_kleisliE. Qed.

Lemma sf_router_signE q :
  resolve (shrincs_R_logged_stateful accept hedged q_s q_h)
    (mkopsig path_rom.SIGN (shrincs_message × 'bool) ('option shrincs_signature)) q =
  sf_router_sign hedged q_s q.
Proof. by rewrite /shrincs_R_logged_stateful /resolve /= coerce_kleisliE. Qed.

Lemma sf_router_hashE x :
  resolve (shrincs_R_logged_stateful accept hedged q_s q_h)
    (mkopsig path_rom.HASH fxmss_sf_hash_input ('option (bytes 32))) x =
  shrincs_stateful_hash_body q_h x.
Proof. by rewrite /shrincs_R_logged_stateful /resolve /= coerce_kleisliE. Qed.

Lemma sf_router_forgeE candidate :
  resolve (shrincs_R_logged_stateful accept hedged q_s q_h)
    (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature) 'bool) candidate =
  sf_router_forge accept candidate.
Proof. by rewrite /shrincs_R_logged_stateful /resolve /= coerce_kleisliE. Qed.

Lemma sf_router_terminal (A : nom_package) :
  terminal_adversary (shrincs_message × shrincs_signature) path_rom.FORGE A ->
  shrincs_fxmss_terminal (A ∘ shrincs_R_logged_stateful accept hedged q_s q_h).
Proof.
  move=> ha.
  apply: (terminal_adversary_link _ _ path_rom.FORGE _ _ _ (sf_candidate accept) ha).
  exact: sf_router_forgeE.
Qed.

End Resolve.

Lemma sf_service_prefix (T : choiceType) L (c : raw_code T) I G forge vf :
  ValidCode L I_forge_prefix c ->
  code_link c (sf_service I G forge vf) = code_link c G.
Proof.
  move=> hc.
  apply: code_link_resolve_eq hc _.
  move=> o ho x.
  fmap_invert ho.
  - exact: sf_genE.
  - exact: sf_signE.
  - exact: sf_hashE.
Qed.

(** The return log lies outside all three old private heaps. *)
Lemma sf_returned_outside :
  shrincs_returned_loc.1 \notin domm shrincs_stateful_sim_private.
Proof.
  rewrite /shrincs_stateful_sim_private !domm_union !in_fsetU !negb_or.
  rewrite /shrincs_prf_locations /shrincs_stateful_locations /shrincs_fxmss_locs
    !domm_set !in_fset1U /=.
  by rewrite !domm0 !in_fset0.
Qed.

Lemma sf_record_sync cm answer :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateful_sim_inv (s0,s1) ⦄
    record_return (shrincs_rom_scheme false) cm answer ≈
    record_return (shrincs_rom_scheme false) cm answer
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ shrincs_stateful_sim_inv (s0,s1) ⦄.
Proof.
  have hv : ValidCode [fmap shrincs_returned_loc] [interface]
      (record_return (shrincs_rom_scheme false) cm answer).
  { rewrite /record_return; ssprove_valid. }
  apply: (r_reflexivity_alt shrincs_stateful_sim_inv _ hv).
  - move=> l hl s0 s1 [hi _].
    apply: hi.
    fmap_invert hl.
    exact: sf_returned_outside.
  - move=> l v hl.
    apply: shrincs_stateful_sim_inv_put.
    fmap_invert hl.
    exact: sf_returned_outside.
Qed.

Lemma sf_router_sign_couple hedged q_s q_h q :
  ⊢ ⦃ fun '(s0,s1) => shrincs_stateful_sim_inv (s0,s1) ⦄
    (answer ← shrincs_prf_sign_body (fun _ => shrincs_prf_randomizer) hedged q_s q ;;
     record_return (shrincs_rom_scheme false) q.1 answer) ≈
    code_link (sf_router_sign hedged q_s q)
      (sf_randomized shrincs_fxmss_sha256
        (shrincs_fxmss_resources_of q_s q_h) sf_forwarded)
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ shrincs_stateful_sim_inv (s0,s1) ⦄.
Proof.
  rewrite /sf_router_sign shrincs_logged_sign_link /sf_randomized
    (sf_service_prefix _ _ _ _ _ _ _ (sf_sign_prefix hedged q_s q)).
  eapply r_bind with (mid := fun '(y0,s0) '(y1,s1) =>
    y0 = y1 /\ shrincs_stateful_sim_inv (s0,s1)).
  - apply: (shrincs_stateful_extend _ false).
    + exact: shrincs_stateful_sign_couple.
    + move=> h hd.
      rewrite /shrincs_prf_sign_body Pr_code_get.
      case: (get_heap h shrincs_prf_st_loc) => [st|]; last reflexivity.
      by rewrite Pr_code_get hd.
    + exact: shrincs_stateful_sign_after_forge.
  - move=> y0 y1.
    eapply (r_fact (y0 = y1) (fun '(s0,s1) => y0 = y1 /\ shrincs_stateful_sim_inv (s0,s1)));
      first by move=> s0 s1 [he _].
    move=> ->.
    eapply rpre_weaken_rule; first exact: sf_record_sync.
    by move=> s0 s1 [_ hi].
Qed.
