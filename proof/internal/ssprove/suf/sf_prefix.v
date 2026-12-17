(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_prefix

    Reachability of the byte log through the linked stateful prefix.
    The local SL simulation can only add to that log. The forwarded
    branch uses the eager SIGN transition with the actual outer message. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games scheme instance
  shape bridge.model bridge.adapter leaf.paths digest.games digest.sampling.
From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.fxmss Require Import digest.filtered repro.games.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.message
  router.split router.stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games
  sf_router sf_alignment sf_history sf_preserve.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope nat_scope.

Lemma sf_history_router P (l : Location) (v : l) :
  fhas shrincs_stateful_locations l ->
  forall h, sf_history P h -> sf_history P (set_heap h l v).
Proof.
  move=> hl h.
  apply: sf_history_put.
  fmap_invert hl; by repeat split.
Qed.

Section Prefix.
Context (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources).
Let G := sf_preassigned P Q sf_forwarded true sf_all.

Lemma sf_gen_history sp :
  preserves_state (sf_history P) (code_link (shrincs_stateful_gen_body sp) G).
Proof.
  have hv : ValidCode shrincs_stateful_locations
      [interface [shrincs_fxmss_op_gen] : { shrincs_fxmss_setup ~> bytes 48 }]
      (shrincs_stateful_gen_body sp).
  { rewrite /shrincs_stateful_gen_body.
    ssprove_valid.
    exact: shrincs_stateful_uniform_keys_valid. }
  apply: preserves_state_link hv (sf_history_router P) _.
  move=> o ho x.
  fmap_invert ho.
  rewrite /G sf_preassigned_gen.
  exact: sf_preserve_gen.
Qed.

Lemma sf_hash_history q_h x :
  preserves_state (sf_history P) (code_link (shrincs_stateful_hash_body q_h x) G).
Proof.
  have hv : ValidCode shrincs_stateful_locations
      [interface [shrincs_fxmss_op_hash] : { shrincs_fxmss_hmsg_input ~> 'option (bytes 32) }]
      (shrincs_stateful_hash_body q_h x).
  { rewrite /shrincs_stateful_hash_body. ssprove_valid. }
  apply: preserves_state_link hv (sf_history_router P) _.
  move=> o ho y.
  fmap_invert ho.
  rewrite /G sf_preassigned_hash.
  exact: sf_preserve_hash.
Qed.

Lemma sf_sign_history hedged q_s q :
  preserves_state (sf_history P) (code_link (sf_router_sign hedged q_s q) G).
Proof.
  move=> h hi out.
  rewrite /sf_router_sign shrincs_logged_sign_link /shrincs_stateful_sign_body.
  cbn [code_link bind].
  rewrite Pr_code_get.
  case: (get_heap h shrincs_stateful_st_loc) => [st|];
    last by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
  cbn [isSome assertD bind code_link].
  rewrite Pr_code_get.
  case: (get_heap h shrincs_stateful_done_loc);
    first by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
  cbn [negb assertD bind code_link].
  rewrite Pr_code_get.
  case: (_ < _); last by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
  cbn [assertD bind code_link].
  rewrite Pr_code_put Pr_code_get Pr_code_put.
  set h1 := set_heap (set_heap h shrincs_stateful_scnt_loc _) shrincs_stateful_log_loc _.
  have hi1 : sf_history P h1.
  { do 2 (apply: sf_history_put; first by repeat split).
    exact hi. }
  case hv: (fxmss_sf_message_valid q.1); last first.
  { exact: sf_preserve_record _ _ None h1 hi1 out. }
  fold @bind.
  fold @code_link.
  case: q.2.
  - (* Stateless simulation only touches the local randomizer table. *)
    apply: (preserves_state_bind (sf_history P) _ _ _ _ h1 hi1 out).
    + apply: (preserves_state_link shrincs_stateful_locations [interface]).
      * rewrite /shrincs_stateful_randomizer. ssprove_valid.
      * exact: sf_history_router.
      * by move=> o /fhas_empty.
    + exact: sf_preserve_record.
  - cbn [code_link].
    rewrite bind_ret /G sf_preassigned_sign.
    exact: (sf_preserve_sign P Q _ _ hv h1 hi1 out).
Qed.

End Prefix.

Definition sf_private : Locations :=
  unionm (shrincs_logged_locations shrincs_stateful_locations) shrincs_fxmss_locs.

Lemma sf_history_separate L l :
  fseparate L sf_private -> fhas L l -> sf_history_outside l.
Proof.
  move=> hs hl.
  have hout := notin_has_separate _ _ _ hl hs.
  rewrite /sf_private /shrincs_logged_locations !domm_union !in_fsetU !negb_or in hout.
  case/andP: hout => /andP [_ hr] hf.
  have hn (k : Location) (hk : fhas shrincs_fxmss_locs k) : k.1 != l.1.
  { apply/eqP => he.
    have hin := fhas_in _ _ hk.
    by rewrite -he hin in hf. }
  rewrite /sf_history_outside.
  repeat split; try (apply: hn; fmap_solve).
  by rewrite domm_set in_fset1U negb_or in hr; rewrite eq_sym; exact: (andP hr).1.
Qed.

Definition sf_linked P Q accept hedged q_s q_h keep :=
  (shrincs_R_logged_stateful accept hedged q_s q_h ∘
    sf_preassigned P Q sf_forwarded true keep)%share.

Lemma sf_prefix_history P Q accept hedged q_s q_h L
    (hs : fseparate L sf_private) {T : choiceType} (c : raw_code T)
    (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c) :
  preserves_state (sf_history P)
    (code_link c (sf_linked P Q accept hedged q_s q_h sf_all)).
Proof.
  apply: preserves_state_link vc _ _.
  - move=> l v hl h.
    exact: sf_history_put (sf_history_separate L l hs hl).
  - move=> o ho x.
    rewrite /sf_linked resolve_link.
    fmap_invert ho.
    + rewrite sf_router_genE. exact: sf_gen_history.
    + rewrite sf_router_signE. exact: sf_sign_history.
    + rewrite sf_router_hashE. exact: sf_hash_history.
Qed.
