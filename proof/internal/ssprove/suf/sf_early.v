(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_early

    Before any UD step the simulator draws the actual secret blocks.
    In hash mode it commits the walks starting at digit zero. In PK
    mode it evaluates these walks and commits the compressed vectors.
    Setup reveals the public seed only after all targets are fixed. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor
  sf_known sf_seed sf_chain sf_input.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_class (hash : bool) : pred tweak :=
  if hash then wots_c_hash_class else wots_c_pk_class.
Definition sf_width (hash : bool) := if hash then 32 * 16 else 1.
Definition sf_budget hash := 2 ^ 64 * sf_width hash.
Definition sf_stride (hash : bool) :=
  if hash then total_query_count 16 (nseq 32 0) else 1.

Definition sf_targets (hash : bool) sp pp a (xs : seq (bytes 16)) :
    seq (tweak * seq UInt8) :=
  let W := sf_W sp a in
  if hash then [seq wq W q | q <- wcommitq W pp 0 (nseq 32 0) xs]
  else [:: (shrincs_fxmss_pk_tweak a, r_compress_encode (chain_ends W pp xs))].

Definition sf_queries hash sp pp (ats : seq shrincs_fxmss_coord)
    (uss : seq (seq (bytes 16))) :=
  flatten [seq sf_targets hash sp pp ax.1 ax.2 | ax <- zip ats uss].

Definition sf_early_one (hash : bool) sp a : raw_code ('list (bytes 16)) :=
  if hash then
    '(xs, _) ← r_chain_tcr_chains sp a (nseq 32 0) ;;
    ret xs
  else
    '(xs, ends) ← cp_chains (sf_W sp a) 0 (nseq 32 0) ;;
    _ ← call [ TQUERY ] : { tweak × 'list ('word U8) ~> bytes 16 }
      (shrincs_fxmss_pk_tweak a, r_compress_encode ends) ;;
    ret xs.

Fixpoint sf_early_batch hash sp (ats : seq shrincs_fxmss_coord) :
    raw_code shrincs_fxmss_key_table :=
  match ats with
  | [::] => ret emptym
  | a :: rest =>
      xs ← sf_early_one hash sp a ;;
      kt ← sf_early_batch hash sp rest ;;
      ret (setm kt a xs)
  end.

Definition sf_early_gen hash (sp : shrincs_fxmss_structure) sd :
    raw_code leaf_opening_public :=
  sto ← get leaf_opening_st_loc ;;
  #assert ~~ isSome sto ;;
  #assert shrincs_fxmss_structure_legal sp.1 sp.2 ;;
  #assert leaf_digest_total (shrincs_fxmss_schedule sp) sd ;;
  _ ← call [ EVAL ] : { tweak × 'list ('word U8) ~> bytes 16 } known_message_pin ;;
  kt ← sf_early_batch hash sp (shrincs_fxmss_schedule sp) ;;
  pp ← call [ GETPP ] : { 'unit ~> bytes 16 } tt ;;
  #put leaf_opening_st_loc := Some (pp, sp) ;;
  #put leaf_opening_keys_loc := kt ;;
  #put known_message_sd_loc := sd ;;
  #put known_message_cache_loc := known_message_cache shrincs_fxmss_sha256 sp pp sd kt ;;
  ret (pp, leaf_opening_roots shrincs_fxmss_sha256 sp pp kt).

Definition sf_answer (hash : bool) sp pp a xs (mw : bytes 32 * leaf_opening_signature)
    : nat * seq UInt8 :=
  let W := sf_W sp a in
  let sg := wcp_sig_decode W mw.2 in
  if hash then
    if sf_searchc (bytes 16) (bytes 16) 32 16 (Fw W) (zeros 16) pp xs
      (digest_of W pp mw.1 sg.2) sg.1 is Some (j, u) then (j, tval u)
    else (0, [::])
  else (0, r_compress_encode (prepared_leaf_forged_ends sp pp a mw)).

Definition sf_early_check hash (q : leaf_opening_opening) : raw_code 'bool :=
  st ← getSome leaf_opening_st_loc ;;
  #assert q.1 < size (shrincs_fxmss_schedule st.2) ;;
  kt ← get leaf_opening_keys_loc ;;
  sd ← get known_message_sd_loc ;;
  let a := leaf_coord_at st.2 q.1 in
  let xs := odflt [::] (getm kt a) in
  let md := leaf_committed_digest sd a in
  let v := leaf_win shrincs_fxmss_sha256 st.2 st.1 a q.2.1 q.2.2 xs &&
    sf_early_gate hash true st.2 st.1 a xs md q.2 in
  if v && ~~ sf_early_gate hash false st.2 st.1 a xs md q.2 then
    let ans := sf_answer hash st.2 st.1 a xs q.2 in
    call [ CHECK ] : { 'nat × 'list ('word U8) ~> 'bool }
      (q.1 * sf_stride hash + ans.1, ans.2)
  else ret v.

Lemma sf_early_one_valid L hash sp a :
  ValidCode L (I_SMTCR shrincs_thf) (sf_early_one hash sp a).
Proof.
  case: hash; rewrite /sf_early_one; eapply valid_bind.
  - exact: r_chain_tcr_chains_valid.
  - by move=> [xs ends]; apply: valid_ret.
  - apply (cp_chains_valid (sf_W sp a) L 0 (nseq 32 0)).
  - move=> [xs ends]; ssprove_valid.
Qed.

Lemma sf_early_batch_valid L hash sp ats :
  ValidCode L (I_SMTCR shrincs_thf) (sf_early_batch hash sp ats).
Proof.
  elim: ats => [|a ats ih]; first exact: valid_ret.
  cbn [sf_early_batch].
  eapply valid_bind; first exact: sf_early_one_valid.
  move=> xs; eapply valid_bind; first exact: ih.
  by move=> kt; apply: valid_ret.
Qed.

#[export] Instance sf_early_gen_valid hash sp sd :
  ValidCode sf_seed_locs (I_SMTCR shrincs_thf) (sf_early_gen hash sp sd).
Proof. rewrite /sf_early_gen; ssprove_valid; exact: sf_early_batch_valid. Qed.

#[export] Instance sf_early_check_valid hash q :
  ValidCode sf_seed_locs (I_SMTCR shrincs_thf) (sf_early_check hash q).
Proof. rewrite /sf_early_check; ssprove_valid. Qed.

#[local] Arguments sf_early_gen : simpl never.
#[local] Arguments sf_early_check : simpl never.
#[local] Arguments known_message_sign_body : simpl never.

Definition sf_R_early hash : package (I_SMTCR shrincs_thf) I_known_message :=
  [package sf_seed_locs;
    [ known_message_gen ] : { shrincs_fxmss_structure × shrincs_fxmss_digest_table ~>
      leaf_opening_public }
      '(sp, sd) {
      sf_early_gen hash sp sd
    };
    [ known_message_sign ] : { 'nat ~> 'option leaf_opening_signature } (j) {
      known_message_sign_body j
    };
    [ known_message_check ] : { leaf_opening_opening ~> 'bool } (q) {
      sf_early_check hash q
    };
    [ known_message_eval ] : { leaf_opening_eval_input ~> bytes 16 } (q) {
      call [ EVAL ] : { tweak × 'list ('word U8) ~> bytes 16 } q
    }
  ].
