(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_dispatch

    Shared terminal argument for the tree and paired-tweak games.
    The client runs the EU extractor only for the selected candidates.
    This permits a separate charge for tree binding at the committed
    digest, before applying any undetectability hop. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude toolkit.denotational_rules toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params scheme games tree.forgery tree.classify shape digest.filtered instance.
From Shrincs.internal.ssprove.suf Require Import sf_games.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_route_handler : Type :=
  shrincs_fxmss_state -> shrincs_fxmss_key_table -> shrincs_fxmss_coord ->
    bytes 32 -> shrincs_fxmss_bytes -> raw_code 'bool.

Definition sf_after (keep select : sf_filter) (safe : shrincs_fxmss_full_keep)
    (bit : bool) : sf_filter :=
  if bit then keep else
    fun st kt sd a md sg =>
      keep st kt sd a md sg &&
        (if select st kt sd a md sg then safe st kt a md sg else true).

Definition sf_dispatch P (fresh : sf_freshness) (keep select : sf_filter)
    (route : sf_route_handler) (cm : shrincs_fxmss_message)
    (sg : shrincs_fxmss_bytes) : raw_code 'bool :=
  st ← getSome shrincs_fxmss_st_loc ;;
  done ← get shrincs_fxmss_done_loc ;;
  #assert ~~ done ;;
  #put shrincs_fxmss_done_loc := true ;;
  lg ← get shrincs_fxmss_log_loc ;;
  kt ← get shrincs_fxmss_keys_loc ;;
  sd ← get shrincs_fxmss_sd_loc ;;
  rt ← get shrincs_fxmss_rt_loc ;;
  if shrincs_fxmss_message_valid cm then
    match shrincs_sf_parse sg with
    | Some (b,r,i,fsig) =>
        let a := (b,i) in
        let pp := st.1.1.1 in
        let bm := shrincs_fxmss_bound_message cm in
        md ← shrincs_fxmss_lookup P (r, ((pp, st.1.2), (a,bm))) ;;
        if shrincs_fxmss_verify P pp st.1.2 a fsig md && fresh lg cm sg &&
          ~~ ((md \in codomm sd) && (getm rt (a,bm) != Some r)) &&
          keep st kt sd a md fsig then
          if select st kt sd a md fsig then route st kt a md fsig else ret true
        else ret false
    | None => ret false
    end
  else ret false.

Lemma sf_dispatch_valid P fresh keep select route I cm sg :
  (forall st kt a md fsig, ValidCode shrincs_fxmss_locs I (route st kt a md fsig)) ->
  ValidCode shrincs_fxmss_locs I (sf_dispatch P fresh keep select route cm sg).
Proof.
  move=> hr.
  rewrite /sf_dispatch.
  ssprove_valid.
  exact: shrincs_fxmss_lookup_valid.
Qed.

Lemma sf_afterE keep select safe bit st kt sd a md sg :
  sf_after keep select safe bit st kt sd a md sg =
  (keep st kt sd a md sg &&
   (if select st kt sd a md sg then bit || safe st kt a md sg else true))%bool.
Proof.
  by rewrite /sf_after; case: bit; case: (select st kt sd a md sg); rewrite ?andbT.
Qed.

Section Dispatch.
Context (P : shrincs_fxmss_params) (fresh : sf_freshness) (keep select : sf_filter)
  (route : sf_route_handler) (safe : shrincs_fxmss_full_keep)
  (bit : bool) (G : raw_package)
  (ready : shrincs_fxmss_state -> shrincs_fxmss_key_table -> heap -> Prop).

Lemma sf_dispatch_known cm sg h :
  (forall st kt h1 mp, ready st kt h1 ->
    ready st kt (set_heap h1 shrincs_fxmss_rom_loc mp)) ->
  (forall st, get_heap h shrincs_fxmss_st_loc = Some st ->
    ready st (get_heap h shrincs_fxmss_keys_loc) (set_heap h shrincs_fxmss_done_loc true)) ->
  (forall st kt a md fsig h1, ready st kt h1 ->
    shrincs_fxmss_verify P st.1.1.1 st.1.2 a fsig md ->
    Pr_code (code_link (route st kt a md fsig) G) h1 =
    Pr_code (ret ((bit || safe st kt a md fsig)%bool)) h1) ->
  Pr_code (code_link (sf_dispatch P fresh keep select route cm sg) G) h =
  Pr_code (sf_local_check P fresh true (sf_after keep select safe bit) cm sg) h.
Proof.
  move=> hput hget hroute.
  rewrite /sf_dispatch /sf_local_check /sf_check.
  cbn [code_link bind].
  rewrite !Pr_code_get.
  case hs: (get_heap h shrincs_fxmss_st_loc) => [st|]; last by [].
  cbn [code_link bind].
  rewrite !Pr_code_get.
  case: (get_heap h shrincs_fxmss_done_loc); first by [].
  cbn [negb assert bind code_link].
  rewrite !Pr_code_put.
  set h1 := set_heap h shrincs_fxmss_done_loc true.
  have hr := hget st hs.
  rewrite !Pr_code_get.
  case: (shrincs_fxmss_message_valid cm); last by [].
  case: (shrincs_sf_parse sg) => [[[[b r] i] fsig]|]; last by [].
  fold (@code_link 'bool).
  rewrite code_link_bind.
  rewrite (code_link_scheme _ _ _ _ (shrincs_fxmss_lookup_valid P [interface] _)).
  have hk : get_heap h1 shrincs_fxmss_keys_loc = get_heap h shrincs_fxmss_keys_loc
    by rewrite /h1 get_set_heap_neq.
  rewrite hk.
  cbn [getSome].
  match goal with
  | |- Pr_code (bind _ ?kl) _ = Pr_code (bind _ ?kr) _ =>
    set leftk := kl; set rightk := kr
  end.
  have hend : forall md h2, ready st (get_heap h shrincs_fxmss_keys_loc) h2 ->
      Pr_code (leftk md) h2 = Pr_code (rightk md) h2.
  { move=> md h2 hr2.
    rewrite /leftk /rightk sf_afterE andbA.
    case hc: (_ && _ && _ && _)%bool; last by [].
    have hv : shrincs_fxmss_verify P st.1.1.1 st.1.2 (b,i) fsig md
      by move: hc => /andP [/andP [/andP [hv _] _] _].
    case: (select _ _ _ _ _ _); last by [].
    exact: hroute hr2 hv. }
  cbv delta [shrincs_fxmss_lookup].
  cbn [bind].
  rewrite !Pr_code_get.
  case: (getm _ _) => [md|].
  - exact: hend md h1 hr.
  - rewrite !bind_assoc.
    apply: Pr_code_bind_stateless => md.
    cbn [bind].
    rewrite !Pr_code_put.
    apply: hend.
    exact: hput hr.
Qed.

End Dispatch.

Local Opaque shrincs_fxmss_lookup.

Lemma sf_check_stable P fresh keep inv cm sg :
  (forall l, fhas shrincs_fxmss_locs l -> get_pre_cond l inv) ->
  put_pre_cond shrincs_fxmss_done_loc true inv ->
  (forall x, code_stable inv (shrincs_fxmss_lookup P x)) ->
  code_stable inv (sf_local_check P fresh true keep cm sg).
Proof.
  move=> hg hp hl.
  rewrite /sf_local_check /sf_check.
  simpl.
  split; first by apply: hg; fmap_solve.
  move=> sto.
  case: sto => [st|]; last by [].
  simpl.
  split; first by apply: hg; fmap_solve.
  move=> done.
  case: done; first by [].
  simpl.
  split; first exact hp.
  do 4 (split; [by apply: hg; fmap_solve | intro]).
  case: (shrincs_fxmss_message_valid cm); last by [].
  case: (shrincs_sf_parse sg) => [[[[a r] i] fsig]|]; last by [].
  apply: code_stable_bind; first exact: hl.
  by move=> md.
Qed.
