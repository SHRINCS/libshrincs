(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_targets

    A successful opening discarded by either binding test supplies
    a differing preimage of a target at the corresponding global
    offset. The chain stride counts only actual walk queries. *)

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
  leaf.fixed_batch leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor
  sf_known sf_seed sf_chain sf_input sf_early.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma sf_target_coord hash sp pp a us :
  all (fun t : tweak => t.1.1.1.1 == a) (unzip1 (sf_targets hash sp pp a us)).
Proof.
  case: hash; last by change ((a == a) && true); rewrite eqxx.
  rewrite /sf_targets /unzip1 -map_comp all_map.
  apply/allP => t ht; change (a == a).
  exact: eqxx.
Qed.

Lemma sf_target_size hash sp pp a us :
  size us = 32 -> size (sf_targets hash sp pp a us) = sf_stride hash.
Proof.
  move=> hus; case: hash; last by [].
  by rewrite /sf_targets size_map /wcommitq size_commit_queries // size_nseq.
Qed.

Lemma sf_stride_bound hash : sf_stride hash <= sf_width hash.
Proof.
  case: hash; last by [].
  by have := total_query_count_le_base 16 (nseq 32 0) isT; rewrite size_nseq.
Qed.

Lemma sf_query_lookup hash sp pp ats uss i j q :
  size uss = size ats -> all (fun us => size us == 32) uss ->
  i < size ats ->
  qnth (sf_targets hash sp pp (nth (uint U8 0, uint U64 0) ats i) (nth [::] uss i)) j =
    Some q ->
  qnth (sf_queries hash sp pp ats uss) (i * sf_stride hash + j) = Some q.
Proof.
  elim: ats uss i => [|a ats ih] [|us uss] i //= [hlen] /andP[/eqP hus huss].
  case: i => [|i] hi hq.
  - rewrite /sf_queries /= mul0n add0n qnth_cat_l //.
    exact: qnth_size hq.
  - rewrite /sf_queries /= mulSn -addnA -{1}(sf_target_size hash sp pp a us hus)
      qnth_cat_r.
    exact: ih hlen huss hi hq.
Qed.

Lemma sf_hash_witness sp pp a xs md (mw : bytes 32 * leaf_opening_signature) :
  size xs = 32 ->
  leaf_win shrincs_fxmss_sha256 sp pp a mw.1 mw.2 xs ->
  sf_ends_gate sp pp a xs md mw -> ~~ sf_pair_gate sp pp a xs md mw ->
  let ans := sf_answer true sp pp a xs mw in
  exists t m0, [/\ qnth (sf_targets true sp pp a xs) ans.1 = Some (t, m0),
    ans.2 != m0 & Th pp t ans.2 = Th pp t m0].
Proof.
  rewrite leaf_win_verify /shrincs_wots_verify /sf_ends_gate.
  move=> hx /and3P[hv /eqP hsz _] /andP[hs he] hn.
  rewrite (negbTE hn) orFb in he.
  move/eqP: he => he.
  pose W := sf_W sp a.
  pose sg := wcp_sig_decode W mw.2.
  have hd := vdigest_valid_msg W pp mw.1 sg.2 hv.
  have hne := sf_changed_values sp pp a xs md mw hs hn.
  have hc := sf_searchcP (bytes 16) (bytes 16) 32 16 (Fw W) (zeros 16) pp xs
    (digest_of W pp mw.1 sg.2) sg.1 _ hx hd hsz he hne.
  rewrite /sf_answer.
  case: sf_searchc hc => [[j u]|] // [t [v [hq hdiff hcol]]].
  have hpos := commit_queries_pos_all W pp 0 (nseq 32 0) xs
    (ltac:(by rewrite size_nseq)) (ltac:(by rewrite all_nseq)).
  have ht := qnth_mem_unzip1 _ _ _ _ hq.
  have hlt : t.2 < 16 := ltn_trans (allP hpos t ht) (ltnSn 15).
  have heval x : Th pp (chain_tweak W t.1 t.2) (tval x) =
    Fc (bytes 16) (bytes 16) 16 (Fw W) pp t x := Fc_wtw W pp t x hlt.
  exists (chain_tweak W t.1 t.2), (tval v); split.
  - by rewrite /sf_targets qnth_map hq.
  - change (wcp_encode_node W u != wcp_encode_node W v).
    by rewrite (eqtype.inj_eq (wcp_encode_node_inj W)).
  - by rewrite !heval.
Qed.

Lemma sf_early_witness hash sp pp a xs md (mw : bytes 32 * leaf_opening_signature) :
  size xs = 32 ->
  leaf_win shrincs_fxmss_sha256 sp pp a mw.1 mw.2 xs ->
  sf_early_gate hash true sp pp a xs md mw ->
  ~~ sf_early_gate hash false sp pp a xs md mw ->
  let ans := sf_answer hash sp pp a xs mw in
  exists t m0, [/\ qnth (sf_targets hash sp pp a xs) ans.1 = Some (t, m0),
    ans.2 != m0 & Th pp t ans.2 = Th pp t m0].
Proof.
  case: hash; first exact: sf_hash_witness.
  rewrite leaf_win_verify /shrincs_wots_verify /sf_early_gate /sf_ends_gate.
  move=> _ /and3P[_ _ /eqP he] hs.
  rewrite hs andTb negb_or => /andP[_ hn].
  exists (shrincs_fxmss_pk_tweak a), (r_compress_encode (chain_ends (sf_W sp a) pp xs)).
  split; first by [].
  - change (r_compress_encode (prepared_leaf_forged_ends sp pp a mw) !=
      r_compress_encode (chain_ends (sf_W sp a) pp xs)).
    by rewrite (eqtype.inj_eq r_compress_encode_inj).
  - exact he.
Qed.
