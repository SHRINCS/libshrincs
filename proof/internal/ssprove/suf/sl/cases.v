(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.cases

    The no-collision FORS branch accepts only the model signature with
    this randomizer. A successful return for the same input would thus
    violate byte freshness. The input pair is fresh even on a previously
    signed message. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.lib Require Import chain.core.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.digest bridge.digits bridge.model bridge.table bridge.verify
  wots.classes wots.schedule wots.universe wots.chain_hop wots.pk_hop
  hypertree.layer hypertree.classify hypertree.forgery hypertree.merkle_extract
  fors.parse fors.nodes fors.classes fors.roots fors.leaf_hop fors.universe
  fors.roots_hop fors.tree fors.tree_hop fors.tree_wit fors.tree_hop_ok
  fors.tree_mem fors.accept_honest sampling.hop sampling.th_form
  sampling.tcr_service sampling.kprog.
From Shrincs.internal.ssprove.slh Require Import fors.branch fors.totality fors.real_split
  fors.branch_accept fors.coverage fors.filtered_pr sampling.hop_perfect.
From Shrincs.internal.ssprove.suf.sl Require Import provenance binding path chain xmss tower fors.
From Shrincs.internal.ssprove.slh Require Import fors.cover fors.sim_final.
From Shrincs.internal.ssprove.suf.sl Require Import router rigid.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_strong_k1 :=
  slh_hybrid slh_strong_tree (slh_hybrid pk_hop slh_k0 false) false.

Definition slh_strong_fors :=
  slh_hybrid slh_strong_chain (slh_k4 slh_strong_k1) false.

Definition slh_strong_acc := slh_repeat_accept slh_strong_fors.

Local Opaque slh_tree_wit slh_fors_leaf_wit slh_fors_roots_wit slh_model_sign
  slh_model_root slh_hybrid slh_wots_case slh_dsa_verify.

Lemma slh_hybrid_miss hop K keys pk cm sg :
  slh_hybrid hop K false keys pk cm sg ->
  K keys pk cm sg /\ hop_wit hop keys pk cm sg = None.
Proof.
  rewrite slh_hybrid_false => /andP [hk hn].
  by split => //; case: (hop_wit _ _ _ _ _) hn.
Qed.

Lemma slh_strong_k1_old keys pk cm sg :
  slh_strong_k1 keys pk cm sg -> slh_k1 keys pk cm sg.
Proof.
  move=> /slh_hybrid_miss [hk ht].
  have [he _] := slh_strong_tree_none _ _ _ _ ht.
  rewrite /slh_k1 slh_hybrid_false.
  apply/andP; split; first exact hk.
  by change (~~ isSome (slh_tree_wit keys pk cm sg)); rewrite he.
Qed.

Lemma slh_strong_fors_facts keys pk cm sg :
  pk.2 = slh_model_root pk.1 keys ->
  slh_dsa_verify cm.2 sg cm.1 pk.1 pk.2 ->
  slh_strong_fors keys pk cm sg ->
  slh_k_fors keys pk cm sg /\ sg = slh_model_sign keys pk cm (slice sg 0 16).
Proof.
  move=> hr hv /slh_hybrid_miss [h4 hc].
  have [/slh_hybrid_miss [h2 hroots] hleaf] := slh_hybrid_miss _ _ _ _ _ _ h4.
  move/andP: h2 => [h1 hw].
  have h1' := slh_strong_k1_old _ _ _ _ h1.
  have [_ ht] := slh_hybrid_miss _ _ _ _ _ _ h1.
  split.
  - rewrite /slh_k_fors !slh_hybrid_false /slh_k2 /slh_andn h1' hw hroots hleaf.
    by [].
  - exact: slh_strong_replay hr hv (slh_k1_fors_case keys pk cm sg hr hv h1' hw)
      hroots hleaf ht hc.
Qed.

Lemma slh_strong_acc_facts st log c :
  st.2.2 = slh_model_root st.2.1 st.1 ->
  slh_strong_acc st log c ->
  [/\ slh_honest_leaves st c, slh_message_valid c.1 &
    c.2 = slh_model_sign st.1 st.2 c.1 (slice c.2 0 16)].
Proof.
  move=> hr ha.
  move/andP: ha => [/andP [hvalid hv] hf].
  have [hk he] := slh_strong_fors_facts _ _ _ _ hr hv hf.
  have h : slh_accept slh_k_fors st [::] c by rewrite /slh_accept hvalid hv hk.
  have [hh [_ hm]] := slh_acc_honest_fors st [::] c hr h.
  by split.
Qed.

Lemma slh_strong_pair st log c returned ilog :
  st.2.2 = slh_model_root st.2.1 st.1 ->
  slh_strong_acc st log c ->
  slh_itsr_returns st.1 st.2 returned ilog ->
  c \notin returned ->
  slh_itsr_input st.2 c \notin ilog.
Proof.
  move=> hr ha hret hf.
  have [_ /andP [hs _] he] := slh_strong_acc_facts st log c hr ha.
  apply/negP => hin.
  have hm := slh_itsr_logged_return _ _ _ _ c.1 (slice c.2 0 16) hret hs hin.
  by rewrite -he -surjective_pairing (negPf hf) in hm.
Qed.
