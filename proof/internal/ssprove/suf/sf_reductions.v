(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_reductions

    In each prepared reduction the candidate is tested at the current
    stage before forwarding a witness. GEN, SIGN, EVAL and the target
    indices are exactly those of the corresponding EU reduction. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra.
From Shrincs.internal.ssprove.suf.grind Require Import experiment instances.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.chain_pre.reduction leaf.chain_pre.sampling leaf.chain_pre.hop
  leaf.grind.reduction leaf.grind.sampling leaf.grind.hop
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_inner.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Import stcrp_option.

Section Reductions.
Context (gate : sf_test).

Definition sf_grind_check (q : leaf_opening_opening) : raw_code 'bool :=
  st ← getSome prepared_leaf_st_loc ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  entries ← get prepared_leaf_entries_loc ;;
  sd ← get prepared_leaf_sd_loc ;;
  let a := leaf_coord_at st.2 q.1 in
  let entry := nth prepared_leaf_default entries q.1 in
  let md := leaf_committed_digest sd a in
  let v := sf_verdict gate 0 st.2 st.1 a md entry q.2 in
  if v && r_grind_hit st.2 st.1 a md entry q.2 then
    call [ SCHECK ] : { 'nat × (bytes 32 × 'nat) ~> 'bool }
      (q.1, (q.2.1, (wcp_sig_decode
        (shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a st.2.1 (uint U8 st.2.2))
          q.2.2).2))
  else ret v.

Lemma sf_grind_valid q :
  ValidCode prepared_leaf_locs (I_STCRP_option shrincs_thf (bytes 32)) (sf_grind_check q).
Proof. rewrite /sf_grind_check; ssprove_valid. Qed.

Definition sf_R_grind :=
  sf_inner (I_STCRP_option shrincs_thf (bytes 32)) r_grind_gen sf_grind_check
    r_grind_gen_valid sf_grind_valid (ltac:(fmap_solve)).

Definition sf_compress_check (q : leaf_opening_opening) : raw_code 'bool :=
  st ← getSome prepared_leaf_st_loc ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  entries ← get prepared_leaf_entries_loc ;;
  sd ← get prepared_leaf_sd_loc ;;
  let a := leaf_coord_at st.2 q.1 in
  let entry := nth prepared_leaf_default entries q.1 in
  let ends := prepared_leaf_forged_ends st.2 st.1 a q.2 in
  let v := sf_verdict gate 1 st.2 st.1 a (leaf_committed_digest sd a) entry q.2 in
  if v && (ends != entry.1.2) then
    call [ CHECK ] : { 'nat × 'list ('word U8) ~> 'bool } (q.1, r_compress_encode ends)
  else ret v.

Lemma sf_compress_valid q :
  ValidCode prepared_leaf_locs (I_SMTCR shrincs_thf) (sf_compress_check q).
Proof. rewrite /sf_compress_check; ssprove_valid. Qed.

Definition sf_R_compress :=
  sf_inner (I_SMTCR shrincs_thf) r_compress_gen sf_compress_check
    r_compress_gen_valid sf_compress_valid (ltac:(fmap_solve)).

Definition sf_chain_tcr_check (q : leaf_opening_opening) : raw_code 'bool :=
  st ← getSome prepared_leaf_st_loc ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  entries ← get prepared_leaf_entries_loc ;;
  sd ← get prepared_leaf_sd_loc ;;
  let a := leaf_coord_at st.2 q.1 in
  let entry := nth prepared_leaf_default entries q.1 in
  let md := leaf_committed_digest sd a in
  let v := sf_verdict gate 2 st.2 st.1 a md entry q.2 in
  if v then
    match prepared_leaf_chain_decision st.2 st.1 a md entry q.2 with
    | Some (j, u) =>
      call [ CHECK ] : { 'nat × 'list ('word U8) ~> 'bool }
        ((r_chain_tcr_offset st.2 st.1 sd q.1 + j)%N, tval u)
    | None => ret v
    end
  else ret v.

Lemma sf_chain_tcr_valid q :
  ValidCode prepared_leaf_locs (I_SMTCR shrincs_thf) (sf_chain_tcr_check q).
Proof. rewrite /sf_chain_tcr_check; ssprove_valid. Qed.

Definition sf_R_chain_tcr :=
  sf_inner (I_SMTCR shrincs_thf) r_chain_tcr_gen sf_chain_tcr_check
    r_chain_tcr_gen_valid sf_chain_tcr_valid (ltac:(fmap_solve)).

Definition sf_chain_pre_check (q : leaf_opening_opening) : raw_code 'bool :=
  st ← getSome prepared_leaf_st_loc ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  entries ← get prepared_leaf_entries_loc ;;
  sd ← get prepared_leaf_sd_loc ;;
  let a := leaf_coord_at st.2 q.1 in
  let entry := nth prepared_leaf_default entries q.1 in
  let md := leaf_committed_digest sd a in
  let v := sf_verdict gate 3 st.2 st.1 a md entry q.2 in
  if v then
    match prepared_leaf_pre_decision st.2 st.1 a md entry q.2 with
    | Some (j, u) =>
      call [ PCHECK ] : { 'nat × 'list ('word U8) ~> 'bool }
        ((r_chain_pre_offset st.2 st.1 sd q.1 + j)%N, tval u)
    | None => ret v
    end
  else ret v.

Lemma sf_chain_pre_valid q :
  ValidCode prepared_leaf_locs (I_SMPRE shrincs_thf) (sf_chain_pre_check q).
Proof. rewrite /sf_chain_pre_check; ssprove_valid. Qed.

Definition sf_R_chain_pre :=
  sf_inner (I_SMPRE shrincs_thf) r_chain_pre_gen sf_chain_pre_check
    r_chain_pre_gen_valid sf_chain_pre_valid (ltac:(fmap_solve)).

End Reductions.
