(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_wire

    The reverse direction of the EU parser correctness lemma. Every
    accepted stateful envelope determines all its bytes, including any
    leading zeroes of the variable-width leaf index. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia ZArith.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape fxmss.model.wire rom.itsr_fibre.

Set Implicit Arguments.
Unset Strict Implicit.

Lemma sf_bytes_range (x : seq UInt8) :
  (0 <= foldl (fun acc b => acc * 256 + wunsigned b) 0 x <
    256 ^ Z.of_nat (size x))%Z.
Proof.
  elim/last_ind: x => [|x b ih]; first by [].
  rewrite size_rcons foldl_rcons Znat.Nat2Z.inj_succ Z.pow_succ_r; first lia.
  have hb := wunsigned_range b.
  change (wbase U8) with 256%Z in hb.
  lia.
Qed.

Lemma sf_index_value n (x : Bytes n) :
  Nat.le n 8 ->
  wunsigned (int_from_bytes U64 x) =
    foldl (fun acc b => acc * 256 + wunsigned b)%Z 0%Z x.
Proof.
  move=> hn.
  have [hl hu] := sf_bytes_range x.
  rewrite size_tuple in hu.
  apply: wunsigned_repr_small.
  split; first exact hl.
  apply (Z.lt_le_trans _ _ _ hu).
  change (256 ^ Z.of_nat n <= 256 ^ 8)%Z.
  apply Z.pow_le_mono_r; lia.
Qed.

Lemma sf_index_bytes n (x : Bytes n) :
  Nat.le n 8 ->
  int_to_bytes (int_from_bytes U64 x) n = x.
Proof.
  move=> hn.
  have hx := sf_bytes_range x.
  rewrite size_tuple -(sf_index_value x hn) in hx.
  apply: val_inj.
  apply: itsr_bytes_fold_inj; first by rewrite !size_tuple.
  by rewrite -!sf_index_value // (@shrincs_fxmss_spec_int_from_to_bytes64 n _ hn hx).
Qed.

Lemma sf_wire_prefix (sg : seq UInt8) n :
  n <= size sg -> slice sg 0 n ++ drop n sg = sg.
Proof.
  move=> hn.
  suff -> : tval (slice sg 0 n) = take n sg by rewrite cat_take_drop.
  apply (@eq_from_nth _ (uint U8 0)).
  - by rewrite size_tuple (size_takel hn).
  - by move=> i; rewrite size_tuple => hi; rewrite nth_slice // nth_take // add0n.
Qed.

Lemma sf_index_width h : Nat.le (shrincs_sf_index_size h) 8.
Proof.
  rewrite /shrincs_sf_index_size /ceildiv.
  set bits := minn _ 64.
  have hbits : bits <= 64 by exact: geq_minr.
  have hd := divn_eq (bits + 8 - 1) 8.
  move/leP: hbits => hbits.
  rewrite addnE subnE mulnE in hd.
  rewrite addnE subnE.
  lia.
Qed.

Lemma sf_parse_encode sg h r i fsig :
  shrincs_sf_parse sg = Some (h,r,i,fsig) ->
  shrincs_sf_encode h r i fsig = Some sg.
Proof.
  case: sg => [|b rest]; first by [].
  rewrite /shrincs_sf_parse.
  case: (b == uint U8 FXMSS_HEIGHT); first by [].
  case: (_ && _); last by [].
  case hs: (size (b :: rest) == shrincs_sf_signature_size b); last by [].
  case: (Z.ltb _ _) => //.
  move=> [<- <- <- <-].
  set n := shrincs_sf_index_size b.
  have hn := sf_index_width b.
  set x := slice (b :: rest) 17 n.
  have hx := sf_bytes_range x.
  rewrite size_tuple -(sf_index_value x hn) in hx.
  have ht : Z.ltb (wunsigned (int_from_bytes U64 x)) (2 ^ Z.of_nat (8 * n)) = true.
  { apply Z.ltb_lt.
    rewrite mulnE Znat.Nat2Z.inj_mul Z.pow_mul_r; try lia.
    exact hx.2. }
  rewrite /shrincs_sf_encode ht (sf_index_bytes x hn) shrincs_fxmss_spec_int_to_byte.
  congr Some.
  have hl : 17 + n <= size (b :: rest).
  { rewrite (eqP hs) /shrincs_sf_signature_size /n.
    exact: leq_trans (leq_trans (leq_addr _ _) (leq_addr _ _)) (leq_addr _ _). }
  have he := sf_wire_prefix hl.
  rewrite (@slice_cat _ 0 17 n) (@slice_cat _ 0 1 16) -!catA in he.
  exact he.
Qed.
