(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_early_state

    In both modes the ordinary known-message state is shared. The
    challenger's target table contains exactly the rows computed from
    the secret blocks that generated this state, in schedule order. *)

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
  sf_known sf_seed sf_chain sf_input sf_early sf_targets sf_early_sample.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_stored pp sp sd kt h :=
  set_heap (set_heap (set_heap (set_heap h leaf_opening_st_loc (Some (pp, sp)))
    leaf_opening_keys_loc kt) known_message_sd_loc sd) known_message_cache_loc
    (known_message_cache shrincs_fxmss_sha256 sp pp sd kt).

Section Early.
Context (hash : bool).

Definition sf_early_rel (po0 po1 : option (bytes 16)) (st : option
  leaf_opening_state)
    (sd : shrincs_fxmss_digest_table) (kt : shrincs_fxmss_key_table) (rv : bool)
      (tw : seq tweak)
    (tg : chMap 'nat (tweak × 'list ('word U8))) : Prop :=
  po0 = po1 /\
  match st with
  | None => rv = false /\ tw = [::] /\ tg = emptym
  | Some (pp, sp) =>
      po0 = Some pp /\ rv = true /\
      shrincs_fxmss_structure_legal sp.1 sp.2 /\
      exists uss, size uss = size (shrincs_fxmss_schedule sp) /\
        all (fun us => size us == 32) uss /\
        kt = leaf_blocks_keys (shrincs_fxmss_schedule sp) uss /\
        tw = unzip1 (sf_queries hash sp pp (shrincs_fxmss_schedule sp) uss) /\
        tg = qmap_from 0 (sf_queries hash sp pp (shrincs_fxmss_schedule sp) uss)
  end.

Definition sf_early_inv : precond :=
  heap_ignore r_compress_private ⋊
  rel_app [:: (lhs, prepared_leaf_pp_loc); (rhs, tcr_pp_loc shrincs_thf);
    (lhs, leaf_opening_st_loc); (lhs, known_message_sd_loc); (lhs,
      leaf_opening_keys_loc); (rhs, tcr_rev_loc);
    (rhs, tcr_tws_loc shrincs_thf); (rhs, tcr_tgts_loc shrincs_thf)] sf_early_rel.

Lemma sf_early_inv_invariant gate b :
  Invariant (loc (sf_seed_game gate))
    (unionm (loc (sf_R_early hash))
      (loc (SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash) b)))
        sf_early_inv.
Proof.
  rewrite /sf_early_inv.
  ssprove_invariant.
  by rewrite /rel_empty /sf_early_rel /=.
Qed.

Lemma sf_early_invE h0 h1 :
  sf_early_inv (h0, h1) ->
  heap_ignore r_compress_private (h0, h1) /\
  sf_early_rel (get_heap h0 prepared_leaf_pp_loc) (get_heap h1 (tcr_pp_loc
    shrincs_thf))
    (get_heap h0 leaf_opening_st_loc) (get_heap h0 known_message_sd_loc)
    (get_heap h0 leaf_opening_keys_loc)
    (get_heap h1 tcr_rev_loc) (get_heap h1 (tcr_tws_loc shrincs_thf))
    (get_heap h1 (tcr_tgts_loc shrincs_thf)).
Proof.
  by [].
Qed.

Lemma sf_early_invI h0 h1 :
  heap_ignore r_compress_private (h0, h1) ->
  sf_early_rel (get_heap h0 prepared_leaf_pp_loc) (get_heap h1 (tcr_pp_loc
    shrincs_thf))
    (get_heap h0 leaf_opening_st_loc) (get_heap h0 known_message_sd_loc)
    (get_heap h0 leaf_opening_keys_loc)
    (get_heap h1 tcr_rev_loc) (get_heap h1 (tcr_tws_loc shrincs_thf))
    (get_heap h1 (tcr_tgts_loc shrincs_thf)) ->
  sf_early_inv (h0, h1).
Proof.
  by move=> hi hr; split.
Qed.

Lemma sf_early_inv_start pp h0 h1 :
  sf_early_inv (h0, h1) -> get_heap h0 leaf_opening_st_loc = None ->
  get_heap h0 prepared_leaf_pp_loc = Some pp ->
  r_compress_block pp false [::] emptym (h0, h1).
Proof.
  move=> /sf_early_invE [hi [he hr]] hs hp.
  rewrite hs in hr.
  move: hr => [hv [hw ht]].
  by split; [exact: hi | split; [exact: hp | split; [rewrite -he | repeat split]]].
Qed.

Lemma sf_early_inv_finish pp sp sd uss h0 h1 :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  size uss = size (shrincs_fxmss_schedule sp) -> all (fun us => size us == 32) uss ->
  r_compress_block pp true (unzip1 (sf_queries hash sp pp (shrincs_fxmss_schedule
    sp) uss))
    (qmap_from 0 (sf_queries hash sp pp (shrincs_fxmss_schedule sp) uss)) (h0,
      h1) ->
  let kt := leaf_blocks_keys (shrincs_fxmss_schedule sp) uss in
  sf_early_inv (sf_stored pp sp sd kt h0, sf_stored pp sp sd
    kt h1).
Proof.
  move=> hsp hlen huss [hi [hl [hr [hv [hw ht]]]]] kt.
  apply: sf_early_invI.
  - rewrite /sf_stored.
    do 4 apply: put_pre_cond_heap_ignore.
    exact: hi.
  - (* Stored keys and target records satisfy the collision relation. *)
    rewrite /sf_stored /sf_early_rel.
    repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
    rewrite hl hr hv hw ht.
    repeat split => //.
    exists uss; repeat split => //.
Qed.

Lemma sf_early_inv_seed_eq h0 h1 :
  sf_early_inv (h0, h1) ->
  get_heap h0 prepared_leaf_pp_loc = get_heap h1 (tcr_pp_loc shrincs_thf).
Proof.
  by move=> /sf_early_invE [_ [he _]].
Qed.

Lemma sf_early_inv_no_seed h0 h1 :
  sf_early_inv (h0, h1) -> get_heap h0 prepared_leaf_pp_loc = None ->
  get_heap h0 leaf_opening_st_loc = None.
Proof.
  move=> /sf_early_invE [hi [he hr]] hp.
  case hs: (get_heap h0 leaf_opening_st_loc) hr => [[pp sp]|] //.
  by rewrite /sf_early_rel hp => -[].
Qed.

Lemma sf_early_inv_pin pp h0 h1 :
  sf_early_inv (h0, h1) -> get_heap h0 leaf_opening_st_loc = None ->
  r_compress_block pp false [::] emptym
    (set_heap h0 prepared_leaf_pp_loc (Some pp),
     set_heap h1 (tcr_pp_loc shrincs_thf) (Some pp)).
Proof.
  move=> /sf_early_invE [hi [he hr]] hs.
  rewrite hs in hr.
  move: hr => [hv [hw ht]].
  split.
  - apply: heap_ignore_set_l.
    + by apply: fhas_in; rewrite /r_compress_private; fmap_solve.
    + apply: heap_ignore_set_r hi.
      by apply: fhas_in; rewrite /r_compress_private; fmap_solve.
  - split; first exact: get_set_heap_eq.
    split; first exact: get_set_heap_eq.
    by rewrite !get_set_heap_neq //; repeat split.
Qed.

Lemma sf_early_block_initial_inv pp h0 h1 :
  r_compress_block pp false [::] emptym (h0, h1) ->
  get_heap h0 leaf_opening_st_loc = None -> sf_early_inv (h0, h1).
Proof.
  move=> [hi [hl [hr [hv [hw ht]]]]] hs.
  apply: sf_early_invI hi _.
  by rewrite /sf_early_rel hl hr hs hv hw ht.
Qed.

End Early.
