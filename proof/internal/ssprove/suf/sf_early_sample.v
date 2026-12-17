(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_early_sample

    Couple ordinary secret sampling with the two SMTCR commitment
    procedures. The all-zero starting vector leaves each secret intact.
    Unlike the EU prepared sampler, no counter is needed at this point. *)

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
  sf_known sf_seed sf_chain sf_input sf_early sf_targets.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma sf_sample_zeros W pp n i :
  sample_seq (dBytes 16) n = sample_sig_roots (bytes 16) (bytes 16) 16
    W (dBytes 16) pp i (nseq n 0).
Proof.
  elim: n i => [|n ih] i; first by [].
  cbn [nseq sample_seq sample_sig_roots].
  by rewrite (ih i.+1).
Qed.

Local Opaque dBytes Th r_compress_block sample_seq sample_sig_roots.

Lemma sf_early_one_spec hash p b {B : choiceType} sp pp a pre
    (K0 K1 : seq (bytes 16) -> raw_code B) (post : postcond B B) :
  a \notin [seq t.1.1.1.1 | t <- unzip1 pre] ->
  size pre + sf_width hash <= p ->
  (forall us, size us = 32 ->
    let targets := pre ++ sf_targets hash sp pp a us in
    ⊢ ⦃ fun '(h0, h1) => r_compress_block pp false
      (unzip1 targets) (qmap_from 0 targets) (h0, h1) ⦄
      K0 us ≈ K1 us ⦃ post ⦄) ->
  ⊢ ⦃ fun '(h0, h1) => r_compress_block pp false (unzip1 pre) (qmap_from 0 pre)
      (h0, h1) ⦄
    bind (sample_seq (dBytes 16) 32) K0 ≈
    bind (code_link (sf_early_one hash sp a)
      (SMTCR_game shrincs_thf (sf_class hash) p b)) K1 ⦃ post ⦄.
Proof.
  rewrite (sf_sample_zeros (Fw (sf_W sp a)) pp 32 0).
  case: hash => hf hb hk; rewrite /sf_class /sf_early_one code_link_bind bind_assoc.
  - eapply (r_chain_tcr_chains_spec p b sp pp a (nseq 32 0) pre).
    + exact: size_nseq.
    + by rewrite all_nseq.
    + move=> i k hi hk'.
      apply/negP => ht.
      have hm := map_f (fun t : tweak => t.1.1.1.1) ht.
      rewrite r_chain_tcr_target_coordinate in hm.
      by move: hf; rewrite hm.
    + exact: hb.
    + move=> us hus; cbv zeta.
      rewrite /wsigs sf_zeros_sigs //.
      exact: hk us hus.
  - eapply (r_compress_chains_spec (sf_W sp a) p b pp
      (r_compress_block pp false (unzip1 pre) (qmap_from 0 pre)) post).
    + by move=> h0 h1 [_ [_ [hr _]]].
    + by rewrite all_nseq.
    + move=> us hus.
      rewrite size_nseq in hus.
      rewrite /wsigs sf_zeros_sigs // /wends (sf_zeros_ends _ _ _ _ _ (zeros 16)) //.
      cbn [code_link bind].
      rewrite bind_assoc.
      eapply r_compress_target_spec.
      * exact: shrincs_fxmss_pk_tweak_class.
      * by rewrite size_map; move: hb; rewrite /sf_width addn1.
      * apply/negP => ht.
        have hm := map_f (fun t : tweak => t.1.1.1.1) ht.
        have he (x : shrincs_fxmss_coord) :
            (shrincs_fxmss_pk_tweak x).1.1.1.1 = x by case: x.
        by rewrite he in hm; apply: (negP hf).
      * have hc := hk us hus.
        rewrite /sf_targets cats1 /unzip1 map_rcons qmap_from_rcons add0n in hc.
        rewrite /unzip1 size_map.
        exact hc.
Qed.

Local Opaque sf_early_one sf_targets bind code_link.

Lemma sf_sample_keys_cons a ats :
  shrincs_fxmss_sample_keys shrincs_fxmss_sha256 (a :: ats) =
    (xs ← sample_seq (dBytes 16) 32 ;;
     kt ← shrincs_fxmss_sample_keys shrincs_fxmss_sha256 ats ;;
     ret (setm kt a xs)).
Proof. by []. Qed.

#[local] Arguments shrincs_fxmss_sample_keys : simpl never.
#[local] Arguments sf_early_batch : simpl never.
#[local] Arguments SMTCR_game : simpl never.

Lemma sf_early_batch_spec hash p b {B : choiceType} sp pp ats pre
    (K0 K1 : shrincs_fxmss_key_table -> raw_code B) (post : postcond B B) :
  uniq ats -> all (fun a => a \notin [seq t.1.1.1.1 | t <- unzip1 pre]) ats ->
  size pre + size ats * sf_width hash <= p ->
  (forall uss, size uss = size ats -> all (fun us => size us == 32) uss ->
    let kt := leaf_blocks_keys ats uss in
    let targets := pre ++ sf_queries hash sp pp ats uss in
    ⊢ ⦃ fun '(h0, h1) =>
      r_compress_block pp false (unzip1 targets) (qmap_from 0 targets) (h0, h1) ⦄
      K0 kt ≈ K1 kt ⦃ post ⦄) ->
  ⊢ ⦃ fun '(h0, h1) =>
    r_compress_block pp false (unzip1 pre) (qmap_from 0 pre) (h0, h1) ⦄
    bind (shrincs_fxmss_sample_keys shrincs_fxmss_sha256 ats) K0 ≈
    bind (code_link (sf_early_batch hash sp ats)
      (SMTCR_game shrincs_thf (sf_class hash) p b)) K1 ⦃ post ⦄.
Proof.
  elim: ats pre K0 K1 => [|a ats ih] pre K0 K1 hu hf hb hc.
  - have h := hc [::] erefl isT.
    rewrite /sf_queries /= cats0 in h.
    exact h.
  - move: hu => /= /andP[hnot hu].
    move: hf => /= /andP[ha hf].
    have hb' : size pre + sf_width hash <= p.
    { apply: leq_trans hb.
      by rewrite [size (a :: ats)]/= mulSn addnA leq_addr. }
    rewrite [sf_early_batch _ _ (_ :: _)]/sf_early_batch.
    rewrite sf_sample_keys_cons code_link_bind
      (bind_assoc (sample_seq (dBytes 16) 32)) (bind_assoc (code_link _ _)).
    eapply sf_early_one_spec; [exact: ha | exact: hb' |].
    move=> us hus; cbv zeta.
    rewrite code_link_bind (bind_assoc (shrincs_fxmss_sample_keys _ _))
      (bind_assoc (code_link _ _)).
    eapply ih; first exact: hu.
    + apply/allP => a' ha'.
      rewrite unzip1_cat map_cat mem_cat negb_or; apply/andP; split.
      * exact: (allP hf a' ha').
      * apply/negP => /mapP[t ht he].
        have /eqP hcoord := allP (sf_target_coord hash sp pp a us) t ht.
        by move: ha'; rewrite he hcoord (negbTE hnot).
    + apply: leq_trans hb.
      rewrite size_cat [size (a :: ats)]/= mulSn addnA leq_add2r leq_add2l.
      by rewrite sf_target_size // sf_stride_bound.
    + move=> uss hlen huss.
      have hlen' : size (us :: uss) = size (a :: ats) by rewrite /= hlen.
      have huss' : all (fun us => size us == 32) (us :: uss).
      { by rewrite /= hus eqxx. }
      have h := hc (us :: uss) hlen' huss'.
      rewrite /sf_queries /= catA in h.
      exact h.
Qed.
