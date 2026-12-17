(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_bytes

    The filtered endpoint cannot accept the committed opening. If the
    digest matches, the exception in the collision filter forces a
    recorded randomizer at this exact bound message. Re-encoding then
    identifies a successful return in the full byte log. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games scheme instance
  shape bridge.model bridge.adapter leaf.paths digest.games digest.sampling.
From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.fxmss Require Import digest.filtered repro.games.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.message
  router.split router.stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games
  sf_router sf_alignment sf_history sf_preserve sf_wire.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope nat_scope.

Lemma sf_fresh_distinct P h st cm p b r i fsig md sg :
  sf_history P h -> get_heap h shrincs_fxmss_st_loc = Some st ->
  fxmss_sf_message_valid cm -> shrincs_sf_parse sg = Some (b,r,i,fsig) ->
  (cm,sg) \notin get_heap h shrincs_returned_loc ->
  ~~ ((md \in codomm (get_heap h shrincs_fxmss_sd_loc)) &&
    (getm (get_heap h shrincs_fxmss_rt_loc) ((b,i),sf_bound p cm) != Some r)) ->
  sf_distinct P st (get_heap h shrincs_fxmss_keys_loc)
    (get_heap h shrincs_fxmss_sd_loc) (b,i) md fsig.
Proof.
  move=> hi hst hv hp hf hc.
  rewrite /sf_distinct.
  apply/negP => /andP [/eqP hd /eqP he].
  have hm : md \in codomm (get_heap h shrincs_fxmss_sd_loc)
    by apply/codommP; exists (b,i).
  rewrite hm andTb negbK in hc.
  rewrite /sf_history hst in hi.
  move/negP: hf; apply.
  apply: (hi cm p (b,i) r md sg hv hd (eqP hc)).
  rewrite /sf_signed_payload in he.
  rewrite /digest_sign_result he.
  exact: sf_parse_encode hp.
Qed.

Local Opaque shrincs_fxmss_lookup shrincs_fxmss_verify.

Lemma sf_check_distinct P h p cm sg :
  sf_history P h ->
  (isSome (shrincs_sf_parse sg) -> (cm,sg) \notin get_heap h shrincs_returned_loc) ->
  Pr_code (sf_local_check P sf_forwarded true sf_all
    (shrincs_fxmss_rom_embed_message p cm) sg) h =
  Pr_code (sf_local_check P sf_forwarded true (sf_distinct P)
    (shrincs_fxmss_rom_embed_message p cm) sg) h.
Proof.
  move=> hi hf.
  rewrite /sf_local_check /sf_check !Pr_code_get.
  case hs: (get_heap h shrincs_fxmss_st_loc) => [st|]; last reflexivity.
  cbn [isSome assertD bind].
  rewrite !Pr_code_get.
  case: (get_heap h shrincs_fxmss_done_loc); first reflexivity.
  cbn [negb assertD bind].
  rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq //.
  rewrite /shrincs_fxmss_message_valid shrincs_fxmss_rom_embed_message_valid.
  case hv: (fxmss_sf_message_valid cm); last reflexivity.
  case hp: (shrincs_sf_parse sg) => [[[[b r] i] fsig]|]; last reflexivity.
  apply: (f_equal (fun c : raw_code 'bool =>
    Pr_code c (set_heap h shrincs_fxmss_done_loc true))).
  apply: bind_cong; first reflexivity.
  apply: functional_extensionality => md.
  have hf' := hf (ltac:(by rewrite hp)).
  case hc: (~~ (_ && _)); last by rewrite !andbF.
  by rewrite (sf_fresh_distinct P h st cm p b r i fsig md sg hi hs hv hp hf' hc).
Qed.

Lemma sf_forge_distinct P Q hedged h candidate :
  sf_history P h ->
  let accept := same_fresh (shrincs_rom_scheme hedged) in
  let check keep := code_link (sf_router_forge accept candidate)
    (sf_preassigned P Q sf_forwarded true keep) in
  Pr_code (check sf_all) h = Pr_code (check (sf_distinct P)) h.
Proof.
  move=> hi.
  cbv zeta.
  rewrite /sf_router_forge /terminal_measure /sf_candidate !code_link_bind.
  cbn [code_link bind].
  rewrite !Pr_code_get.
  case: (get_heap h shrincs_stateful_st_loc) => [st|];
    last by rewrite /= !Pr_code_sample !dlet_null_ext.
  cbn [isSome assertD bind code_link fst snd].
  rewrite !Pr_code_get.
  case: (get_heap h shrincs_stateful_done_loc);
    first by rewrite /= !Pr_code_sample !dlet_null_ext.
  cbn [negb assertD bind code_link].
  rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq //.
  rewrite !bind_ret /sf_preassigned !sf_forgeE.
  apply: sf_check_distinct.
  - apply: sf_history_put hi. by repeat split.
  - rewrite get_set_heap_neq // /same_fresh.
    case: candidate => cm sg /=.
    case: fxmss_sf_message_valid => //=.
    case: (_ \in _) => //=.
    case hn: ((cm,sg) \notin get_heap h shrincs_returned_loc) => //=.
    by case: (isSome (shrincs_sf_parse sg)).
Qed.
