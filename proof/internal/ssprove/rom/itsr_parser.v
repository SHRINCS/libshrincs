(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_parser

    Pure parsing of a full stateless message digest. Public context tags
    remain in every entry, exactly as in the concrete ITSR game. The pin
    below separates parsing from the concrete H_msg_sl evaluation. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Definition shrincs_itsr_digest (digest : bytes 32) :
    Bytes FORS_DIGEST_SIZE * UInt64 * UInt32 :=
  let fors_digest := slice digest 0 FORS_DIGEST_SIZE in
  let tree_bytes := slice digest FORS_DIGEST_SIZE SPHX_DIGEST_TREE_INDEX_SIZE in
  let leaf_bytes := slice digest (FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE)
    SPHX_DIGEST_LEAF_INDEX_SIZE in
  let tree := wrepr U64 (Z.modulo (wunsigned (int_from_bytes U64 tree_bytes))
    (Z.pow 2 (Z.of_nat SPHX_TREE_INDEX_BITS))) in
  let leaf := wrepr U32 (Z.modulo (wunsigned (int_from_bytes U32 leaf_bytes))
    (Z.pow 2 (Z.of_nat SPHX_XMSS_HEIGHT))) in
  (fors_digest, tree, leaf).

Definition shrincs_itsr_parse
    (m : bytes 16 * (bytes 16 * seq UInt8)) (digest : bytes 32) :
    {fset shrincs_itsr_entry} :=
  let: (md, tree, leaf) := shrincs_itsr_digest digest in
  let I := (Z.to_nat (wunsigned tree) * 512 + Z.to_nat (wunsigned leaf))%nat in
  fset [seq (m.1, m.2.1, I, j, nth 0%nat (base_2b md 13 10) j)
    | j <- iota 0 10].

Lemma shrincs_itsr_digest_pin R m :
  slh_dsa_digest_message R m.1 m.2.1 m.2.2 =
  shrincs_itsr_digest (kh_eval shrincs_itsr_khf R m).
Proof. by []. Qed.

Lemma shrincs_itsr_parse_pin R m :
  shrincs_itsr_g R m =
  shrincs_itsr_parse m (kh_eval shrincs_itsr_khf R m).
Proof. by []. Qed.
