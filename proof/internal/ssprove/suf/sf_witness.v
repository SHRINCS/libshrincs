(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_witness

    After excluding equal grinding outputs the remaining witnesses do
    not depend on message freshness. Lift the compression, chain and
    preimage arguments to every opening test. In the refusal case the
    all-15 digit vector is the same as for EU. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra
  chain.pre_loops chain.pre_terminal.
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
  sf_input sf_prepared sf_inner sf_reductions.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Witnesses.
Context (gate : sf_test).

Lemma sf_compress_real_check_decision sp pp a md entry mw :
  (if sf_verdict gate 1 sp pp a md entry mw &&
       (prepared_leaf_forged_ends sp pp a mw != entry.1.2)
   then (r_compress_encode (prepared_leaf_forged_ends sp pp a mw) != r_compress_encode
     entry.1.2) &&
     (th_eval shrincs_thf pp (shrincs_fxmss_pk_tweak a)
       (r_compress_encode (prepared_leaf_forged_ends sp pp a mw)) ==
      th_eval shrincs_thf pp (shrincs_fxmss_pk_tweak a) (r_compress_encode entry.1.2))
   else sf_verdict gate 1 sp pp a md entry mw) =
  sf_verdict gate 1 sp pp a md entry mw.
Proof.
  apply: r_compress_check_real.
  exact: sf_verdict_collision.
Qed.

Lemma sf_compress_ideal_check_decision sp pp a md entry mw :
  (if sf_verdict gate 1 sp pp a md entry mw &&
       (prepared_leaf_forged_ends sp pp a mw != entry.1.2)
   then false else sf_verdict gate 1 sp pp a md entry mw) =
  sf_verdict gate 2 sp pp a md entry mw.
Proof.
  by rewrite r_compress_check_ideal sf_verdict_ideal.
Qed.

Local Opaque Th.
#[local] Arguments digest_of : simpl never.
#[local] Arguments shrincs_wots_verify : simpl never.
#[local] Arguments known_message_digits : simpl never.
#[local] Arguments prepared_leaf_forged_ends : simpl never.
#[local] Arguments prepared_leaf_chain_decision : simpl never.
#[local] Arguments prepared_leaf_pre_decision : simpl never.

Lemma sf_chain_tcr_verdict_facts sp pp a md entry mw c :
  known_message_find shrincs_fxmss_sha256 sp pp a md = Some c ->
  entry.2 = Some c -> sf_verdict gate 2 sp pp a md entry mw ->
  let W := shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2) in
  let sg := wcp_sig_decode W mw.2 in
  [/\ valid_digest W (digest_of W pp mw.1 sg.2),
    size sg.1 == 32,
    prepared_leaf_forged_ends sp pp a mw = entry.1.2 &
    digest_of W pp mw.1 sg.2 != known_message_digits shrincs_fxmss_sha256 sp pp a md].
Proof.
  move=> hfind hentry.
  rewrite (sf_verdict_before_chain gate 2 sp pp a md entry mw (leqnn _)).
  cbv zeta.
  have h20 : (2 == 0) = false by [].
  have h22 : (2 < 2) = false by [].
  rewrite h20 h22 /shrincs_wots_verify.
  move=> /andP[/andP[/andP[/and3P[hvd hsz _] _] hgr] /eqP hends].
  split; [exact hvd | exact hsz | exact hends |].
  rewrite hentry in hgr; exact hgr.
Qed.

Lemma sf_chain_tcr_dec_collision sp pp a md mw (us : seq (bytes 16)) jc u :
  size us = 32 ->
  let W := shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2) in
  let entry := r_compress_sample_entry sp pp a md us in
  sf_verdict gate 2 sp pp a md entry mw ->
  prepared_leaf_chain_decision sp pp a md entry mw = Some (jc, u) ->
  exists t v,
    [/\ qnth (wcommitq W pp 0 (known_message_digits shrincs_fxmss_sha256 sp pp a md) us)
      jc =
        Some (t, v),
      u != v &
      Fc (wcp_PP W) (wcp_N W) (wcp_w W) (Fw W) pp t u =
      Fc (wcp_PP W) (wcp_N W) (wcp_w W) (Fw W) pp t v].
Proof.
  move=> hus W entry hwin hdec.
  have [c [hfind hdig]] := r_chain_tcr_dec_digit sp pp a md entry mw jc u hdec.
  have hentry : entry.2 = Some c by rewrite /entry /r_compress_sample_entry hfind.
  have [hvd hsz hends hne] :=
    sf_chain_tcr_verdict_facts sp pp a md entry mw c hfind hentry hwin.
  have hgood := find_counter_good W pp md c hfind.
  rewrite /prepared_leaf_forged_ends /entry /r_compress_sample_entry hdig in hends.
  rewrite hdig in hne.
  have hcol := wtcr_decisionP W pp md mw.1 c (wcp_sig_decode W mw.2).2
    us (wcp_sig_decode W mw.2).1 hgood hus hvd hsz hends hne.
  rewrite /prepared_leaf_chain_decision /entry /r_compress_sample_entry hdig in hdec.
  rewrite hdec in hcol.
  by rewrite hdig.
Qed.

Lemma sf_chain_tcr_encoded_collision sp pp a md mw us jc u :
  size us = 32 ->
  sf_verdict gate 2 sp pp a md (r_compress_sample_entry sp pp a md us) mw ->
  prepared_leaf_chain_decision sp pp a md (r_compress_sample_entry sp pp a md us) mw =
    Some (jc, u) ->
  exists t m0,
    [/\ qnth (r_chain_tcr_targets sp pp a md us) jc = Some (t, m0),
      tval u != m0 & Th pp t (tval u) = Th pp t m0].
Proof.
  move=> hus hwin hdec.
  have [t [v [hq hne hcol]]] := sf_chain_tcr_dec_collision sp pp a md mw us jc u hus hwin
    hdec.
  set W := shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2).
  have hus' : size us = size (known_message_digits shrincs_fxmss_sha256 sp pp a md) by
    rewrite
    known_message_digits_length.
  have hpos := commit_queries_pos_all W pp 0
    (known_message_digits shrincs_fxmss_sha256 sp pp a md) us hus' (r_compress_digits_wf
      sp pp a md).
  have ht := qnth_mem_unzip1 _ _ _ _ hq.
  have hlt : t.2 < 16 := ltn_trans (allP hpos t ht) (ltnSn 15).
  have heval x : Th pp (chain_tweak W t.1 t.2) (tval x) =
    Fc (bytes 16) (bytes 16) 16 (Fw W) pp t x := Fc_wtw W pp t x hlt.
  exists (chain_tweak W t.1 t.2), (tval v); split.
  - rewrite /r_chain_tcr_targets qnth_map hq.
    by [].
  - change (wcp_encode_node W u != wcp_encode_node W v).
    by rewrite (eqtype.inj_eq (wcp_encode_node_inj W)).
  - by rewrite !heval.
Qed.

Lemma sf_chain_tcr_table_collision sp pp sd uss i mw jc u :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  size uss = size (shrincs_fxmss_schedule sp) -> all (fun us => size us == 32) uss ->
  i < size (shrincs_fxmss_schedule sp) ->
  let a := leaf_coord_at sp i in
  let entry := nth prepared_leaf_default (r_chain_tcr_entries sp pp sd
    (shrincs_fxmss_schedule sp) uss)
    i in
  sf_verdict gate 2 sp pp a (leaf_committed_digest sd a) entry mw ->
  prepared_leaf_chain_decision sp pp a (leaf_committed_digest sd a) entry mw = Some (jc,
    u) ->
  exists t m0,
    [/\ getm (qmap_from 0 (r_chain_tcr_queries sp pp sd (shrincs_fxmss_schedule sp)
      uss))
        (r_chain_tcr_offset sp pp sd i + jc) = Some (t, m0),
      tval u != m0 & Th pp t (tval u) = Th pp t m0].
Proof.
  move=> hsp hlen huss hi a entry hwin hdec.
  have hi' : i < shrincs_fxmss_leaf_count sp.1 sp.2.
  { by rewrite -(leaf_schedule_length sp hsp). }
  have hn := leaf_schedule_nth sp i hsp hi'.
  have hus : size (nth [::] uss i) = 32.
  { apply/eqP; apply: (allP huss).
    apply: mem_nth.
    by rewrite hlen. }
  have he : entry = r_compress_sample_entry sp pp a
      (leaf_committed_digest sd a) (nth [::] uss i).
  { by rewrite /entry (r_chain_tcr_entries_nth _ _ _ _ _ _ hlen hi) hn. }
  rewrite he in hwin hdec.
  have [t [m0 [hq hne hcol]]] := sf_chain_tcr_encoded_collision sp pp a
    (leaf_committed_digest sd a) mw (nth [::] uss i) jc u hus hwin hdec.
  exists t, m0; split=> //.
  have hm := qmap_from_get 0 (r_chain_tcr_queries sp pp sd (shrincs_fxmss_schedule sp)
    uss)
    (r_chain_tcr_offset sp pp sd i + jc).
  rewrite add0n in hm.
  rewrite hm /r_chain_tcr_offset.
  apply: (r_chain_tcr_queries_lookup sp pp sd (shrincs_fxmss_schedule sp) uss i jc
    (t, m0) hlen huss hi).
  by rewrite hn.
Qed.

Local Opaque pre_decision tcr_decision sigs_of ends_from_sig Fc.

Lemma sf_chain_pre_terminal sp pp a md mw (us : seq (bytes 16)) :
  size us = 32 ->
  let W := shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2) in
  let entry := r_compress_sample_entry sp pp a md us in
  sf_verdict gate 3 sp pp a md entry mw ->
  exists jc x t u,
    [/\ prepared_leaf_pre_decision sp pp a md entry mw = Some (jc, x),
        qnth (pre_queries (bytes 16) 0 (known_message_digits shrincs_fxmss_sha256 sp pp
          a md) us)
          jc =
          Some (t, u)
      & Fc (wcp_PP W) (wcp_N W) (wcp_w W) (Fw W) pp t x =
        Fc (wcp_PP W) (wcp_N W) (wcp_w W) (Fw W) pp t u].
Proof.
  move=> hus W entry.
  rewrite -sf_verdict_chain.
  move=> /andP[hv ht].
  move: hv; rewrite (sf_verdict_before_chain gate 2 sp pp a md entry mw (leqnn _)).
  cbv zeta.
  have h20 : (2 == 0) = false by [].
  have h22 : (2 < 2) = false by [].
  rewrite h20 h22 /shrincs_wots_verify.
  move=> /andP[/andP[/andP[/and3P[hvd hsz _] _] hgr] /eqP hends].
  have hvm := vdigest_valid_msg W pp mw.1 (wcp_sig_decode W mw.2).2 hvd.
  have hcoord := r_chain_pre_coord sp pp a md
    (digest_of W pp mw.1 (wcp_sig_decode W mw.2).2) hvm hgr.
  have hnone : prepared_leaf_chain_decision sp pp a md entry mw = None.
  { by move: ht; case: (prepared_leaf_chain_decision _ _ _ _ _ _). }
  rewrite prepared_leaf_chain_decisionE /entry /r_compress_sample_entry in hnone.
  rewrite /prepared_leaf_forged_ends /entry /r_compress_sample_entry !wcendsE in hends.
  rewrite prepared_leaf_pre_decisionE /entry /r_compress_sample_entry /wpre_dec.
  exact: (pre_terminal (wcp_PP W) (wcp_N W) 32 16 (wcp_constant_sum W)
    (Fw W) pp (known_message_digits shrincs_fxmss_sha256 sp pp a md) us
    (wcp_sig_decode W mw.2).1 (digest_of W pp mw.1 (wcp_sig_decode W mw.2).2)
    (known_message_digits_length shrincs_fxmss_sha256 sp pp a md) (r_compress_digits_wf sp
      pp a md)
    hus hvm hsz hcoord hends hnone).
Qed.

Lemma sf_chain_pre_terminal_zero sp pp a md mw (us : seq (bytes 16)) :
  size us = 32 ->
  sf_verdict gate 4 sp pp a md (r_compress_sample_entry sp pp a md us) mw = false.
Proof.
  move=> hus.
  rewrite -sf_verdict_preimage.
  case hv: (sf_verdict gate 3 sp pp a md (r_compress_sample_entry sp pp a md us) mw)
    => //.
  have [jc [x [t [u [hdec _ _]]]]] := sf_chain_pre_terminal sp pp a md mw us hus hv.
  by rewrite hdec.
Qed.

Lemma sf_chain_pre_encoded_preimage sp pp a md mw us jc u :
  size us = 32 ->
  sf_verdict gate 3 sp pp a md (r_compress_sample_entry sp pp a md us) mw ->
  prepared_leaf_pre_decision sp pp a md (r_compress_sample_entry sp pp a md us) mw =
    Some (jc, u) ->
  exists t m0,
    qnth (r_chain_pre_targets sp pp a md us) jc = Some (t, m0) /\
      Th pp t (tval u) = Th pp t m0.
Proof.
  move=> hus hwin hdec.
  have [jc' [u' [t [v [hdec' hq hcol]]]]] :=
    sf_chain_pre_terminal sp pp a md mw us hus hwin.
  rewrite hdec in hdec'; case: hdec' => he1 he2.
  subst jc' u'.
  set W := shrincs_fxmss_leaf_params shrincs_fxmss_sha256 a sp.1 (uint U8 sp.2).
  have hus' : size us = size (known_message_digits shrincs_fxmss_sha256 sp pp a md) by
    rewrite
    known_message_digits_length.
  have hpos := pre_queries_pos_all W 0
    (known_message_digits shrincs_fxmss_sha256 sp pp a md) us hus' (r_compress_digits_wf
      sp pp a md).
  have ht := qnth_mem_unzip1 _ _ _ _ hq.
  have hlt : t.2 < 16 := ltn_trans (allP hpos t ht) (ltnSn 15).
  have heval x : Th pp (chain_tweak W t.1 t.2) (tval x) =
    Fc (bytes 16) (bytes 16) 16 (Fw W) pp t x := Fc_wtw W pp t x hlt.
  exists (chain_tweak W t.1 t.2), (tval v); split.
  - rewrite /r_chain_pre_targets qnth_map hq.
    by [].
  - by rewrite !heval.
Qed.

Lemma sf_chain_pre_table_preimage sp pp sd uss i mw jc u :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  size uss = size (shrincs_fxmss_schedule sp) -> all (fun us => size us == 32) uss ->
  i < size (shrincs_fxmss_schedule sp) ->
  let a := leaf_coord_at sp i in
  let entry := nth prepared_leaf_default (r_chain_pre_entries sp pp sd
    (shrincs_fxmss_schedule sp) uss)
    i in
  sf_verdict gate 3 sp pp a (leaf_committed_digest sd a) entry mw ->
  prepared_leaf_pre_decision sp pp a (leaf_committed_digest sd a) entry mw = Some (jc,
    u) ->
  exists t m0,
    getm (qmap_from 0 (r_chain_pre_queries sp pp sd (shrincs_fxmss_schedule sp) uss))
        (r_chain_pre_offset sp pp sd i + jc) = Some (t, m0) /\
      Th pp t (tval u) = Th pp t m0.
Proof.
  move=> hsp hlen huss hi a entry hwin hdec.
  have hi' : i < shrincs_fxmss_leaf_count sp.1 sp.2.
  { by rewrite -(leaf_schedule_length sp hsp). }
  have hn := leaf_schedule_nth sp i hsp hi'.
  have hus : size (nth [::] uss i) = 32.
  { apply/eqP; apply: (allP huss).
    apply: mem_nth.
    by rewrite hlen. }
  have he : entry = r_compress_sample_entry sp pp a
      (leaf_committed_digest sd a) (nth [::] uss i).
  { by rewrite /entry (r_chain_pre_entries_nth _ _ _ _ _ _ hlen hi) hn. }
  rewrite he in hwin hdec.
  have [t [m0 [hq hcol]]] := sf_chain_pre_encoded_preimage sp pp a
    (leaf_committed_digest sd a) mw (nth [::] uss i) jc u hus hwin hdec.
  exists t, m0; split=> //.
  have hm := qmap_from_get 0 (r_chain_pre_queries sp pp sd (shrincs_fxmss_schedule sp)
    uss)
    (r_chain_pre_offset sp pp sd i + jc).
  rewrite add0n in hm.
  rewrite hm /r_chain_pre_offset.
  apply: (r_chain_pre_queries_lookup sp pp sd (shrincs_fxmss_schedule sp) uss i jc
    (t, m0) hlen huss hi).
  by rewrite hn.
Qed.

End Witnesses.
