(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_preserve

    The eager FXMSS prefix preserves provenance. In the SIGN case the
    router's log update belongs to the same transition as the backend
    write, even if the signer consumes a leaf and returns None. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games scheme instance
  shape bridge.model bridge.adapter leaf.paths digest.games digest.sampling.
From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.fxmss Require Import digest.filtered repro.games.
From Shrincs.internal.ssprove.suf Require Import games prf_games sf_games sf_history.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope nat_scope.

Lemma sf_history_frame P L {T : choiceType} (c : raw_code T) :
  (forall l, fhas L l -> sf_history_outside l) ->
  ValidCode L [interface] c -> preserves_state (sf_history P) c.
Proof.
  move=> hn vc.
  rewrite -(code_link_scheme L T c emptym vc).
  apply: preserves_state_link vc _ _.
  - move=> l v hl h.
    exact: sf_history_put (hn l hl).
  - by move=> o /fhas_empty.
Qed.

Lemma sf_preserve_record P cm answer :
  preserves_state (sf_history P) (record_return (shrincs_rom_scheme false) cm answer).
Proof.
  move=> h hi out.
  rewrite sf_record_step => /in_dunit ->.
  case: answer => [sg|]; last exact hi.
  exact: sf_history_return hi.
Qed.

Local Opaque shrincs_fxmss_node shrincs_fxmss_sign shrincs_fxmss_lookup_keys
  shrincs_fxmss_sample_keys shrincs_fxmss_sample_digests.

Lemma sf_preserve_gen P Q setup :
  preserves_state (sf_history P) (digest_gen_body P Q setup).
Proof.
  move=> h hi out.
  rewrite -[digest_gen_body P Q setup]bind_ret /digest_gen_body
    /G_forge_digest_filtered /G_forge_filtered digest_gen_step.
  case hs: (get_heap h shrincs_fxmss_st_loc) => [st|].
  - by rewrite in_dinsupp dnullE eqxx.
  cbn [isSome negb andb].
  case: (_ && _); last by rewrite in_dinsupp dnullE eqxx.
  move=> /dinsupp_dlet [pp _].
  rewrite -in_dinsupp => /dinsupp_dlet [ks _].
  rewrite -in_dinsupp => /dinsupp_dlet [kp _].
  rewrite -in_dinsupp => /dinsupp_dlet [kt _].
  rewrite -in_dinsupp => /dinsupp_dlet [sd _].
  case: isSome; last by rewrite dnullE eqxx.
  rewrite -in_dinsupp Pr_code_ret => /in_dunit ->.
  exact: sf_history_gen hi hs.
Qed.

Lemma sf_preserve_hash P Q x :
  preserves_state (sf_history P) (digest_hash_body P Q x).
Proof.
  rewrite digest_hash_resolve.
  apply: (sf_history_frame _ [fmap shrincs_fxmss_done_loc;
    shrincs_fxmss_hcnt_loc; shrincs_fxmss_rom_loc]).
  - move=> l hl. fmap_invert hl; by repeat split.
  - rewrite /repro_hash_body /shrincs_fxmss_lookup.
    ssprove_valid.
Qed.

Lemma sf_preserve_sign P Q cm p :
  fxmss_sf_message_valid cm ->
  preserves_state (sf_history P)
    (answer ← digest_sign_body P Q (shrincs_fxmss_rom_embed_message p cm) ;;
     record_return (shrincs_rom_scheme false) cm answer).
Proof.
  move=> hv h hi out.
  rewrite digest_sign_step.
  case hs: (get_heap h shrincs_fxmss_st_loc) => [st|];
    last by rewrite in_dinsupp dnullE eqxx.
  case: (get_heap h shrincs_fxmss_done_loc);
    first by rewrite in_dinsupp dnullE eqxx.
  case: (_ < _); last by rewrite in_dinsupp dnullE eqxx.
  rewrite /shrincs_fxmss_message_valid shrincs_fxmss_rom_embed_message_valid hv.
  set h1 := set_heap (set_heap h shrincs_fxmss_scnt_loc _) shrincs_fxmss_log_loc _.
  have hi1 : sf_history P h1.
  { do 2 (apply: sf_history_put; first by repeat split).
    exact hi. }
  case: shrincs_fxmss_select_leaf => [a|];
    last exact: sf_preserve_record _ _ _ _ hi1 out.
  case: (get_heap h shrincs_fxmss_ks_loc) => [ks|];
    last by rewrite in_dinsupp dnullE eqxx.
  case: (get_heap h shrincs_fxmss_kp_loc) => [kp|];
    last by rewrite in_dinsupp dnullE eqxx.
  move=> /dinsupp_dlet [r _].
  rewrite -in_dinsupp => /dinsupp_dlet [md hm].
  rewrite -in_dinsupp sf_record_step => /in_dunit ->.
  set h2 := set_heap h1 shrincs_fxmss_next_loc _.
  have hi2 : sf_history P h2 by apply: sf_history_put hi1; repeat split.
  have hk : get_heap h2 shrincs_fxmss_keys_loc = get_heap h shrincs_fxmss_keys_loc
    by rewrite /h2 /h1 !get_set_heap_neq.
  rewrite -hk.
  apply: sf_history_sign hi2 _ hv _.
  - by rewrite /h2 /h1 !get_set_heap_neq.
  - move=> md'.
    rewrite /h2 /h1 !get_set_heap_neq // => he.
    by rewrite he in hm; have -> := in_dunit hm.
Qed.
