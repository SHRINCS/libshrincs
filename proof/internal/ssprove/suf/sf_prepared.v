(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_prepared

    Replace the EU freshness test in the UD client and the prepared
    games by a predicate on the selected counter, committed digest and
    candidate opening. The leaf-root games themselves are unchanged.
    Stages 0 through 4 successively exclude grinding, compression,
    chain collision and chain preimage witnesses. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_test : Type :=
  option nat -> bytes 32 -> (bytes 32 * leaf_opening_signature) -> bool.

Section Tests.
Context (gate : sf_test).

Definition sf_leaf_input : sf_leaf_gate :=
  fun sp pp a _ md mw =>
    gate (known_message_find shrincs_fxmss_sha256 sp pp a md) md mw.

Definition sf_ud_check (q : leaf_opening_opening) : raw_code 'bool :=
  st ← getSome leaf_ctx_ud_st ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  roots ← get leaf_ctx_ud_roots ;;
  sd ← get leaf_ctx_ud_sd ;;
  let a := leaf_coord_at st.2 q.1 in
  ret ((leaf_recover shrincs_fxmss_sha256 st.2 st.1 a q.2.1 q.2.2 ==
    Some (nth (zeros 16) roots q.1)) &&
    gate (known_message_find shrincs_fxmss_sha256 st.2 st.1 a
      (leaf_committed_digest sd a)) (leaf_committed_digest sd a) q.2).

Lemma sf_ud_check_valid I q :
  ValidCode leaf_ctx_ud_locs I (sf_ud_check q).
Proof. rewrite /sf_ud_check; ssprove_valid. Qed.

Local Opaque leaf_ctx_ud_gen leaf_ctx_ud_sign sf_ud_check.

Definition sf_C_roots : package I_leaf_prepared_ud I_known_message.
Proof.
  notypeclasses refine [package leaf_ctx_ud_locs;
    [ known_message_gen ] : { shrincs_fxmss_structure × shrincs_fxmss_digest_table ~>
      leaf_opening_public }
      '(sp, sd) {
      leaf_ctx_ud_gen sp sd
    };
    [ known_message_sign ] : { 'nat ~> 'option leaf_opening_signature } (j) {
      leaf_ctx_ud_sign j };
    [ known_message_check ] : { leaf_opening_opening ~> 'bool } (q) {
      sf_ud_check q
    };
    [ known_message_eval ] : { leaf_opening_eval_input ~> bytes 16 } (q) {
      call [ EVAL ] : { leaf_opening_eval_input ~> bytes 16 } q
    }
  ].
  ssprove_valid;
    first [exact: leaf_ctx_ud_gen_valid | exact: leaf_ctx_ud_sign_valid |
    exact: sf_ud_check_valid].
Defined.

Lemma sf_ud_genE sp sd :
  resolve (sf_C_roots)
    (known_message_gen, (shrincs_fxmss_structure × shrincs_fxmss_digest_table,
      leaf_opening_public)) (sp, sd) =
    leaf_ctx_ud_gen sp sd.
Proof. by rewrite /sf_C_roots /resolve /= coerce_kleisliE. Qed.

Lemma sf_ud_signE j :
  resolve (sf_C_roots)
    (known_message_sign, ('nat, 'option leaf_opening_signature)) j =
    leaf_ctx_ud_sign j.
Proof. by rewrite /sf_C_roots /resolve /= coerce_kleisliE. Qed.

Lemma sf_ud_checkE q :
  resolve (sf_C_roots)
    (known_message_check, (leaf_opening_opening, 'bool)) q =
    sf_ud_check q.
Proof. by rewrite /sf_C_roots /resolve /= coerce_kleisliE. Qed.

Lemma sf_ud_evalE q :
  resolve (sf_C_roots)
    (known_message_eval, (leaf_opening_eval_input, bytes 16)) q =
    (call [ EVAL ] : { leaf_opening_eval_input ~> bytes 16 } q).
Proof. by rewrite /sf_C_roots /resolve /= coerce_kleisliE. Qed.

Definition sf_verdict_pre_chain (r : nat) sp pp a md (entry :
  prepared_leaf_entry)
    (mw : bytes 32 * leaf_opening_signature) : bool :=
  let W := shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2) in
  let sg := wcp_sig_decode W mw.2 in
  let v := shrincs_wots_verify W pp
    (Th pp (shrincs_fxmss_pk_tweak a) (r_compress_encode entry.1.2)) mw.1 sg &&
    gate entry.2 md mw in
  let hit := isSome entry.2 &&
    (digest_of W pp mw.1 sg.2 == known_message_digits shrincs_fxmss_sha256 sp pp a md)
      in
  v && (if r == 0 then true else ~~ hit) &&
    (if r < 2 then true else prepared_leaf_forged_ends sp pp a mw == entry.1.2).

Definition sf_verdict_pre_preimage (r : nat) sp pp a md entry mw : bool :=
  if r < 3 then sf_verdict_pre_chain r sp pp a md entry mw
  else sf_verdict_pre_chain r sp pp a md entry mw &&
    ~~ isSome (prepared_leaf_chain_decision sp pp a md entry mw).

Definition sf_verdict (r : nat) sp pp a md entry mw : bool :=
  if r < 4 then sf_verdict_pre_preimage r sp pp a md entry mw
  else sf_verdict_pre_preimage r sp pp a md entry mw &&
    ~~ isSome (prepared_leaf_pre_decision sp pp a md entry mw).

Definition sf_prepared_check (r : nat) (q : leaf_opening_opening) : raw_code 'bool :=
  st ← getSome prepared_leaf_st_loc ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  entries ← get prepared_leaf_entries_loc ;;
  sd ← get prepared_leaf_sd_loc ;;
  let a := leaf_coord_at st.2 q.1 in
  ret (sf_verdict r st.2 st.1 a (leaf_committed_digest sd a)
    (nth prepared_leaf_default entries q.1) q.2).

#[export] Instance sf_prepared_check_valid I r q : ValidCode prepared_leaf_locs I
  (sf_prepared_check r q).
Proof.
  rewrite /sf_prepared_check; ssprove_valid.
Qed.

#[local] Arguments prepared_leaf_gen : simpl never.
#[local] Arguments prepared_leaf_sign : simpl never.
#[local] Arguments sf_prepared_check : simpl never.

Definition sf_prepared (r : nat) : game I_known_message :=
  [package prepared_leaf_locs;
    [ known_message_gen ] : { shrincs_fxmss_structure × shrincs_fxmss_digest_table ~>
      leaf_opening_public }
      '(sp, sd) {
      prepared_leaf_gen sp sd
    };
    [ known_message_sign ] : { 'nat ~> 'option leaf_opening_signature } (j) {
      prepared_leaf_sign j
    };
    [ known_message_check ] : { leaf_opening_opening ~> 'bool } (q) {
      sf_prepared_check r q
    };
    [ known_message_eval ] : { leaf_opening_eval_input ~> bytes 16 } (q) {
      pp ← prepared_leaf_seed ;;
      ret (Th pp q.1 q.2)
    }
  ].

Local Opaque Th prepared_leaf_chain_decision prepared_leaf_pre_decision.
#[local] Arguments prepared_leaf_chain_decision : simpl never.

Lemma sf_verdict_collision sp pp a md entry mw :
  sf_verdict 1 sp pp a md entry mw ->
  Th pp (shrincs_fxmss_pk_tweak a) (r_compress_encode (prepared_leaf_forged_ends sp pp a
    mw)) =
    Th pp (shrincs_fxmss_pk_tweak a) (r_compress_encode entry.1.2).
Proof.
  change (sf_verdict_pre_chain 1 sp pp a md entry mw ->
    Th pp (shrincs_fxmss_pk_tweak a) (r_compress_encode (prepared_leaf_forged_ends sp pp a
      mw)) =
      Th pp (shrincs_fxmss_pk_tweak a) (r_compress_encode entry.1.2)).
  rewrite /sf_verdict_pre_chain /= !andbT.
  move=> /andP[/andP[/and3P[_ _ /eqP he] _] _].
  exact: he.
Qed.

#[local] Arguments shrincs_wots_verify : simpl never.
#[local] Arguments prepared_leaf_forged_ends : simpl never.
#[local] Arguments digest_of : simpl never.
#[local] Arguments known_message_digits : simpl never.

Lemma sf_verdict_ideal sp pp a md entry mw :
  sf_verdict 1 sp pp a md entry mw &&
    (prepared_leaf_forged_ends sp pp a mw == entry.1.2) =
  sf_verdict 2 sp pp a md entry mw.
Proof.
  have h (v hit ends : bool) :
      (v && ~~ hit && true) && ends = v && ~~ hit && ends.
  { by rewrite andbT. }
  rewrite /sf_verdict /sf_verdict_pre_preimage
    /sf_verdict_pre_chain.
  exact: h.
Qed.

Lemma sf_prepared_evalE r q :
  resolve (sf_prepared r)
    (known_message_eval, (leaf_opening_eval_input, bytes 16)) q =
    (pp ← prepared_leaf_seed ;; ret (Th pp q.1 q.2)).
Proof. by rewrite /sf_prepared /resolve /= coerce_kleisliE. Qed.

Lemma sf_prepared_genE r sp sd :
  resolve (sf_prepared r) (known_message_gen, (shrincs_fxmss_structure ×
    shrincs_fxmss_digest_table,
    leaf_opening_public)) (sp, sd) =
  prepared_leaf_gen sp sd.
Proof.
  by rewrite /sf_prepared /resolve /= coerce_kleisliE.
Qed.

Lemma sf_prepared_signE r j :
  resolve (sf_prepared r) (known_message_sign, ('nat, 'option
    leaf_opening_signature)) j = prepared_leaf_sign j.
Proof.
  by rewrite /sf_prepared /resolve /= coerce_kleisliE.
Qed.

Lemma sf_prepared_checkE r q :
  resolve (sf_prepared r) (known_message_check, (leaf_opening_opening, 'bool)) q =
    sf_prepared_check r q.
Proof.
  by rewrite /sf_prepared /resolve /= coerce_kleisliE.
Qed.


Lemma sf_verdict_chain sp pp a md entry mw :
  sf_verdict 2 sp pp a md entry mw &&
    ~~ isSome (prepared_leaf_chain_decision sp pp a md entry mw) =
  sf_verdict 3 sp pp a md entry mw.
Proof.
  have hbase : sf_verdict_pre_chain 2 sp pp a md entry mw =
      sf_verdict_pre_chain 3 sp pp a md entry mw.
  { by rewrite /sf_verdict_pre_chain. }
  change (sf_verdict_pre_chain 2 sp pp a md entry mw &&
    ~~ isSome (prepared_leaf_chain_decision sp pp a md entry mw) =
    sf_verdict_pre_chain 3 sp pp a md entry mw &&
    ~~ isSome (prepared_leaf_chain_decision sp pp a md entry mw)).
  by rewrite hbase.
Qed.

Lemma sf_verdict_before_chain r sp pp a md entry mw :
  r <= 2 ->
  sf_verdict r sp pp a md entry mw =
    let W := shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2) in
    let sg := wcp_sig_decode W mw.2 in
    let v := shrincs_wots_verify W pp
      (Th pp (shrincs_fxmss_pk_tweak a) (r_compress_encode entry.1.2)) mw.1 sg &&
      gate entry.2 md mw in
    let hit := isSome entry.2 &&
      (digest_of W pp mw.1 sg.2 == known_message_digits shrincs_fxmss_sha256 sp pp a md)
        in
    v && (if r == 0 then true else ~~ hit) &&
      (if r < 2 then true else prepared_leaf_forged_ends sp pp a mw == entry.1.2).
Proof.
  move=> hr.
  have hr' : r < 3 := hr.
  have hr4 : r < 4 := leq_trans hr (leqnSn 2).
  by rewrite /sf_verdict /sf_verdict_pre_preimage hr4 hr'
    /sf_verdict_pre_chain.
Qed.

Lemma sf_verdict_before_preimage r sp pp a md entry mw :
  r < 4 ->
  sf_verdict r sp pp a md entry mw =
  sf_verdict_pre_preimage r sp pp a md entry mw.
Proof.
  by move=> hr; rewrite /sf_verdict hr.
Qed.

Lemma sf_verdict_preimage sp pp a md entry mw :
  sf_verdict 3 sp pp a md entry mw &&
    ~~ isSome (prepared_leaf_pre_decision sp pp a md entry mw) =
  sf_verdict 4 sp pp a md entry mw.
Proof.
  have hbase : sf_verdict_pre_chain 3 sp pp a md entry mw =
      sf_verdict_pre_chain 4 sp pp a md entry mw.
  { by rewrite /sf_verdict_pre_chain. }
  change ((sf_verdict_pre_chain 3 sp pp a md entry mw &&
      ~~ isSome (prepared_leaf_chain_decision sp pp a md entry mw)) &&
      ~~ isSome (prepared_leaf_pre_decision sp pp a md entry mw) =
    (sf_verdict_pre_chain 4 sp pp a md entry mw &&
      ~~ isSome (prepared_leaf_chain_decision sp pp a md entry mw)) &&
      ~~ isSome (prepared_leaf_pre_decision sp pp a md entry mw)).
  by rewrite hbase.
Qed.

End Tests.
