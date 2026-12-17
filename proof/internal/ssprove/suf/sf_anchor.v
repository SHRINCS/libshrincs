(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_anchor

    The extractor compares both children at every step. On an anchor
    result with an authentication path of the required length, this pins
    every sibling. Therefore equality of the WOTS+C opening also pins
    the complete FXMSS payload. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs.internal.ssprove.lib.math Require Import
  bin_tree tree_paths full_tree_paths merkle tree_lookup.
From Shrincs Require Import spec schemes games.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games scheme model.nodes model.auth tree.encoding tree.model leaf.paths
  leaf.context paired.routing instance tree.nodes leaf.opening leaf.known_message_game
    tree.forgery
  leaf.commitments tree.classify leaf.known_message paired.targets paired.reduction
  leaf.outer_state.
From Shrincs.internal.ssprove.suf Require Import sf_history sf_wire.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Lia.

#[local] Open Scope nat_scope.

Section Merkle.
Context {A : eqType} (hash : seq bool -> A -> A -> A).

Lemma sf_val_ap_total pos p ap a :
  size ap = size p -> isSome (val_ap hash pos p ap a).
Proof.
  elim: p pos ap => [|b p ih] pos [|s ap] //= /succn_inj hs.
  have := ih (rcons pos b) ap hs.
  by case: val_ap.
Qed.

Lemma sf_extract_anchor pos t p ap a :
  size ap = size p ->
  extract hash pos t p ap a = FAnchor ->
  cons_ap hash pos t p = Some ap.
Proof.
  elim: p pos t ap => [|b p ih] pos [x|l r] [|s ap] //= /succn_inj hs;
    have ht := sf_val_ap_total (rcons pos b) p ap a hs;
    case: (val_ap hash (rcons pos b) p ap a) ht => [c|] // _.
  case: b.
  - case: eqP => // -[-> _] he.
    by rewrite (ih _ _ _ hs he).
  - case: eqP => // -[_ ->] he.
    by rewrite (ih _ _ _ hs he).
Qed.

End Merkle.

Lemma sf_auth_bytes (sg : seq UInt8) start n :
  flatten [seq tval v | v <- [seq slice sg (k * 16) 16 | k <- iota start n]] =
    tval (slice sg (start * 16) (n * 16)).
Proof.
  elim: n start => [|n ih] start; first by [].
  rewrite mulSn slice_cat.
  cbn [iota map flatten].
  by rewrite /= ih mulSn [16 + _]addnC.
Qed.

Lemma sf_payload_bytes (sg : shrincs_fxmss_bytes) z :
  size sg = 2 + WOTS_C_CHAINS_SIZE + (255 - z) * 16 ->
  slice sg 0 (2 + WOTS_C_CHAINS_SIZE) ++
    flatten [seq tval n | n <- rev (shrincs_fxmss_signature_auth z sg)] = sg.
Proof.
  move=> hs.
  rewrite /shrincs_fxmss_signature_auth revK sf_auth_bytes mul0n.
  have hd : size (drop (2 + WOTS_C_CHAINS_SIZE) sg) = (255-z) * 16
    by rewrite size_drop hs addKn.
  have ht := sf_wire_prefix (leqnn (size (drop (2 + WOTS_C_CHAINS_SIZE) sg))).
  rewrite drop_size cats0 hd in ht.
  rewrite ht.
  apply: sf_wire_prefix.
  by rewrite hs leq_addr.
Qed.

Section Anchor.
Let P := shrincs_fxmss_sha256.

Lemma sf_anchor_auth st kt a md sg :
  shrincs_fxmss_structure_legal st.2.1 st.2.2 ->
  shrincs_fxmss_full_case P st kt a md sg = Some FAnchor ->
  leaf_ctx_auth st.1.1.1 st.2 (leaf_opening_roots P st.2 st.1.1.1 kt) a =
    Some (shrincs_fxmss_signature_auth (Z.to_nat (wunsigned a.1)) sg).
Proof.
  move=> hsp.
  have ht := leaf_value_tree_honest P st.2 st.1.1.1 kt hsp.
  change (leaf_ctx_tree st.2 (leaf_opening_roots P st.2 st.1.1.1 kt) =
    shrincs_fxmss_value_tree P st.1.1.1 (fun c => odflt [::] (getm kt c))
      st.2.1 st.2.2) in ht.
  rewrite /leaf_ctx_auth ht /shrincs_fxmss_full_case.
  case: shrincs_fxmss_leaf_recover => [node|] //= [he].
  apply: sf_extract_anchor he.
  by rewrite /shrincs_fxmss_signature_auth size_rev size_map size_iota
    /shrincs_fxmss_signature_path size_path_of_idx.
Qed.

Lemma sf_anchor_payload st kt a md sg :
  shrincs_fxmss_structure_legal st.2.1 st.2.2 ->
  st.1.2 = shrincs_fxmss_honest_node P (fun c => odflt [::] (getm kt c))
    st.1.1.1 st.2.1 st.2.2 255 0%Z ->
  shrincs_fxmss_verify P st.1.1.1 st.1.2 a sg md ->
  shrincs_fxmss_full_case P st kt a md sg = Some FAnchor ->
  (sf_signed_payload P st kt a md == Some sg) =
  (leaf_sign_at P st.2 st.1.1.1 a (odflt [::] (getm kt a)) md ==
    Some (slice sg 0 (2 + WOTS_C_CHAINS_SIZE))).
Proof.
  move=> hsp hr hv hc.
  have [ha _] := leaf_outer_anchor P st kt a md sg hsp hr hv hc.
  have he := sf_anchor_auth st kt a md sg hsp hc.
  have hs : size sg =
      2 + WOTS_C_CHAINS_SIZE + (255 - Z.to_nat (wunsigned a.1)) * 16.
  { move: hv.
    rewrite /shrincs_fxmss_verify /shrincs_fxmss_recover.
    by case: ifP => // /andP [/eqP hs _]. }
  rewrite /sf_signed_payload /shrincs_fxmss_lookup_keys
    (leaf_outer_sign_honest st.2 st.1.1.1 kt a md hsp ha) he.
  case: leaf_sign_at => [ws|]; last by [].
  apply/eqP/eqP.
  - move=> [heq].
    by rewrite -heq slice_cat_head.
  - move=> [->].
    by rewrite sf_payload_bytes.
Qed.

End Anchor.
