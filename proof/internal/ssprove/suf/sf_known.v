(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_known

    The outer client checks the transcript and sends the recovered
    WOTS+C opening at an anchored leaf to the known-message game. The
    latter tests an opening predicate instead of EU digest freshness.
    Setup, signing and evaluation are unchanged. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_leaf_gate : Type :=
  shrincs_fxmss_structure -> bytes 16 -> shrincs_fxmss_coord ->
    seq (bytes 16) -> bytes 32 -> (bytes 32 * leaf_opening_signature) -> bool.

Definition sf_strong_gate : sf_leaf_gate :=
  fun sp pp a xs md mw =>
    ~~ ((mw.1 == md) &&
      (leaf_sign_at shrincs_fxmss_sha256 sp pp a xs md == Some mw.2)).

Definition sf_known_check (gate : sf_leaf_gate) (q : leaf_opening_opening) :
    raw_code 'bool :=
  st ← getSome leaf_opening_st_loc ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  kt ← get leaf_opening_keys_loc ;;
  sd ← get known_message_sd_loc ;;
  let a := leaf_coord_at st.2 q.1 in
  let xs := odflt [::] (getm kt a) in
  ret (leaf_win shrincs_fxmss_sha256 st.2 st.1 a q.2.1 q.2.2 xs &&
    gate st.2 st.1 a xs (leaf_committed_digest sd a) q.2).

#[export] Instance sf_known_check_valid gate I q :
  ValidCode known_message_locs I (sf_known_check gate q).
Proof. rewrite /sf_known_check; ssprove_valid. Qed.

#[local] Arguments known_message_gen_body : simpl never.
#[local] Arguments known_message_sign_body : simpl never.
#[local] Arguments sf_known_check : simpl never.

Definition sf_known (gate : sf_leaf_gate) : game I_known_message :=
  [package known_message_locs;
    [ known_message_gen ] : { shrincs_fxmss_structure × shrincs_fxmss_digest_table ~>
      leaf_opening_public }
      '(sp, sd) {
      known_message_gen_body shrincs_fxmss_sha256 sp sd
    };
    [ known_message_sign ] : { 'nat ~> 'option leaf_opening_signature } (j) {
      known_message_sign_body j
    };
    [ known_message_check ] : { leaf_opening_opening ~> 'bool } (q) {
      sf_known_check gate q
    };
    [ known_message_eval ] : { leaf_opening_eval_input ~> bytes 16 } (q) {
      pp ← leaf_opening_seed shrincs_fxmss_sha256 ;;
      ret (shrincs_fxmss_hash_eval shrincs_fxmss_sha256 pp q.1 q.2)
    }
  ].

Lemma sf_known_checkE gate q :
  resolve (sf_known gate) (known_message_check, (leaf_opening_opening, 'bool)) q =
  sf_known_check gate q.
Proof. by rewrite /sf_known /resolve /= coerce_kleisliE. Qed.

Lemma sf_known_link_check gate q :
  resolve (known_message_coll_filter ∘ sf_known gate)%pack
    (known_message_check, (leaf_opening_opening, 'bool)) q =
  sf_known_check gate q.
Proof.
  rewrite resolve_link /known_message_coll_filter /resolve /= coerce_kleisliE.
  cbn [code_link].
  by rewrite !bind_ret sf_known_checkE.
Qed.

Definition sf_ctx_forge_query (fresh : sf_freshness) (cm : shrincs_fxmss_message) (sg : shrincs_fxmss_bytes)
  :
    raw_code ('option leaf_opening_opening) :=
  st ← getSome shrincs_fxmss_st_loc ;;
  done ← get shrincs_fxmss_done_loc ;;
  #assert ~~ done ;;
  #put shrincs_fxmss_done_loc := true ;;
  lg ← get shrincs_fxmss_log_loc ;;
  sd ← get shrincs_fxmss_sd_loc ;;
  rt ← get shrincs_fxmss_rt_loc ;;
  roots ← get leaf_ctx_roots_loc ;;
  if shrincs_fxmss_message_valid cm then
    match shrincs_sf_parse sg with
    | Some (h, r, i, fsig) =>
      let a := (h, i) in
      let pp := st.1.1.1 in
      let bm := shrincs_fxmss_bound_message cm in
      md ← shrincs_fxmss_lookup shrincs_fxmss_sha256 (r, ((pp, st.1.2), (a, bm))) ;;
      if shrincs_fxmss_verify shrincs_fxmss_sha256 pp st.1.2 a fsig md &&
        fresh lg cm sg &&
        ~~ ((md \in codomm sd) && (getm rt (a, bm) != Some r)) then
        match leaf_ctx_case st roots a md fsig with
        | Some FAnchor => ret (Some (leaf_slot st.2 a,
            (md, slice fsig 0 (2 + WOTS_C_CHAINS_SIZE))))
        | _ => ret None
        end
      else ret None
    | None => ret None
    end
  else ret None.

Definition sf_ctx_forge fresh cm sg : raw_code 'bool :=
  query ← sf_ctx_forge_query fresh cm sg ;;
  match query with
  | Some q => call [ known_message_check ] : { leaf_opening_opening ~> 'bool } q
  | None => ret false
  end.

Lemma sf_ctx_forge_query_valid fresh cm sg :
  ValidCode leaf_ctx_locs I_known_message (sf_ctx_forge_query fresh cm sg).
Proof.
  rewrite /sf_ctx_forge_query.
  ssprove_valid.
  exact: leaf_ctx_lookup_valid.
Qed.

Lemma sf_ctx_forge_valid fresh cm sg :
  ValidCode leaf_ctx_locs I_known_message (sf_ctx_forge fresh cm sg).
Proof.
  rewrite /sf_ctx_forge.
  eapply valid_bind; first exact: sf_ctx_forge_query_valid.
  by move=> [q|]; ssprove_valid.
Qed.

Definition sf_R_known Q fresh :=
  sf_service _ (R_known_message Q) (sf_ctx_forge fresh) (sf_ctx_forge_valid fresh).
