(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_fibre

    The full digest is recovered from its parsed fields and 81 unused bits.
    Finite cardinalities then give the exact, constant parser fibre size. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.slh.bridge Require Import digest.
From Shrincs.internal.ssprove.rom Require Import itsr_parser itsr_coverage.
From Shrincs.internal.ssprove.lib.toolkit Require Import byte_sampling.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt Lia.

Definition itsr_byte_pair a b := (a * 256 + b)%nat.

Definition itsr_fors_acc (v : nat -> nat) :=
  let a0 := itsr_byte_pair (v 0) (v 1) in
  let a1 := itsr_byte_pair (itsr_byte_pair (a0 %% 8) (v 2)) (v 3) in
  let a2 := itsr_byte_pair (a1 %% 64) (v 4) in
  let a3 := itsr_byte_pair (itsr_byte_pair (a2 %% 2) (v 5)) (v 6) in
  let a4 := itsr_byte_pair (itsr_byte_pair (a3 %% 16) (v 7)) (v 8) in
  let a5 := itsr_byte_pair (a4 %% 128) (v 9) in
  let a6 := itsr_byte_pair (itsr_byte_pair (a5 %% 4) (v 10)) (v 11) in
  let a7 := itsr_byte_pair (a6 %% 32) (v 12) in
  let a8 := itsr_byte_pair (v 13) (v 14) in
  let a9 := itsr_byte_pair (itsr_byte_pair (a8 %% 8) (v 15)) (v 16) in
  [:: a0; a1; a2; a3; a4; a5; a6; a7; a8; a9].

Definition itsr_fors_digits (v : nat -> nat) :=
  let a := itsr_fors_acc v in
  [:: nth 0 a 0 %/ 8; nth 0 a 1 %/ 64; nth 0 a 2 %/ 2;
      nth 0 a 3 %/ 16; nth 0 a 4 %/ 128; nth 0 a 5 %/ 4;
      nth 0 a 6 %/ 32; nth 0 a 7;
      nth 0 a 8 %/ 8; nth 0 a 9 %/ 64].

Lemma itsr_fors_digits_pin (x : seq UInt8) :
  base_2b x 13 10 = itsr_fors_digits (fun j => byte_val (nth (uint U8 0) x j)).
Proof.
rewrite base_2bE /itsr_fors_digits /itsr_fors_acc /itsr_byte_pair.
rewrite /base_2b_step /=.
rewrite !mul0n !add0n !addn1 !divn1 !modn1 !mul0n !add0n.
by [].
Qed.

Lemma itsr_byte_pair_inj a b c d : b < 256 -> d < 256 ->
  itsr_byte_pair a b = itsr_byte_pair c d -> a = c /\ b = d.
Proof.
move=> hb hd he.
have hq := congr1 (fun n => n %/ 256) he.
have hr := congr1 (fun n => n %% 256) he.
rewrite /itsr_byte_pair !divnMDl // !divn_small // in hq.
rewrite !addn0 in hq.
rewrite /itsr_byte_pair !modnMDl !modn_small // in hr.
Qed.

Arguments itsr_byte_pair_inj {a b c d}.

Lemma itsr_divmod_inj n a b :
  a %/ n = b %/ n -> a %% n = b %% n -> a = b.
Proof.
move=> hq hr.
by rewrite (divn_eq a n) hq hr -divn_eq.
Qed.

Arguments itsr_divmod_inj {n a b}.

Lemma itsr_byte_pair_mod64 a b : itsr_byte_pair a b %% 64 = b %% 64.
Proof.
rewrite /itsr_byte_pair -[256]/((4 * 64)%nat) mulnA modnMDl.
by [].
Qed.

Lemma itsr_fors_digits_inj (v w : nat -> nat) :
  (forall j, v j < 256) -> (forall j, w j < 256) ->
  itsr_fors_digits v = itsr_fors_digits w ->
  v 16 %% 64 = w 16 %% 64 -> forall j, j < 17 -> v j = w j.
Proof.
move=> hv hw hd hp.
pose a0 := itsr_byte_pair (v 0) (v 1).
pose a1 := itsr_byte_pair (itsr_byte_pair (a0 %% 8) (v 2)) (v 3).
pose a2 := itsr_byte_pair (a1 %% 64) (v 4).
pose a3 := itsr_byte_pair (itsr_byte_pair (a2 %% 2) (v 5)) (v 6).
pose a4 := itsr_byte_pair (itsr_byte_pair (a3 %% 16) (v 7)) (v 8).
pose a5 := itsr_byte_pair (a4 %% 128) (v 9).
pose a6 := itsr_byte_pair (itsr_byte_pair (a5 %% 4) (v 10)) (v 11).
pose a7 := itsr_byte_pair (a6 %% 32) (v 12).
pose a8 := itsr_byte_pair (v 13) (v 14).
pose a9 := itsr_byte_pair (itsr_byte_pair (a8 %% 8) (v 15)) (v 16).
pose b0 := itsr_byte_pair (w 0) (w 1).
pose b1 := itsr_byte_pair (itsr_byte_pair (b0 %% 8) (w 2)) (w 3).
pose b2 := itsr_byte_pair (b1 %% 64) (w 4).
pose b3 := itsr_byte_pair (itsr_byte_pair (b2 %% 2) (w 5)) (w 6).
pose b4 := itsr_byte_pair (itsr_byte_pair (b3 %% 16) (w 7)) (w 8).
pose b5 := itsr_byte_pair (b4 %% 128) (w 9).
pose b6 := itsr_byte_pair (itsr_byte_pair (b5 %% 4) (w 10)) (w 11).
pose b7 := itsr_byte_pair (b6 %% 32) (w 12).
pose b8 := itsr_byte_pair (w 13) (w 14).
pose b9 := itsr_byte_pair (itsr_byte_pair (b8 %% 8) (w 15)) (w 16).
change ([:: a0 %/ 8; a1 %/ 64; a2 %/ 2; a3 %/ 16; a4 %/ 128; a5 %/ 4; a6 %/ 32; a7; a8 %/ 8; a9 %/ 64] =
  [:: b0 %/ 8; b1 %/ 64; b2 %/ 2; b3 %/ 16; b4 %/ 128; b5 %/ 4; b6 %/ 32; b7; b8 %/ 8; b9 %/ 64]) in hd.
have h0 := congr1 (fun ds => nth 0 ds 0) hd.
have h1 := congr1 (fun ds => nth 0 ds 1) hd.
have h2 := congr1 (fun ds => nth 0 ds 2) hd.
have h3 := congr1 (fun ds => nth 0 ds 3) hd.
have h4 := congr1 (fun ds => nth 0 ds 4) hd.
have h5 := congr1 (fun ds => nth 0 ds 5) hd.
have h6 := congr1 (fun ds => nth 0 ds 6) hd.
have h7 := congr1 (fun ds => nth 0 ds 7) hd.
have h8 := congr1 (fun ds => nth 0 ds 8) hd.
have h9 := congr1 (fun ds => nth 0 ds 9) hd.
cbn [nth] in h0, h1, h2, h3, h4, h5, h6, h7, h8, h9.
have hr9 : a9 %% 64 = b9 %% 64.
{ by rewrite /a9 /b9 !itsr_byte_pair_mod64. }
have he9 := itsr_divmod_inj h9 hr9.
rewrite /a9 /b9 in he9.
have [ht9_0 hv16] := itsr_byte_pair_inj (hv 16) (hw 16) he9.
have [hr8 hv15] := itsr_byte_pair_inj (hv 15) (hw 15) ht9_0.
have he8 := itsr_divmod_inj h8 hr8.
rewrite /a8 /b8 in he8.
have [hv13 hv14] := itsr_byte_pair_inj (hv 14) (hw 14) he8.
rewrite /a7 /b7 in h7.
have [hr6 hv12] := itsr_byte_pair_inj (hv 12) (hw 12) h7.
have he6 := itsr_divmod_inj h6 hr6.
rewrite /a6 /b6 in he6.
have [ht6_0 hv11] := itsr_byte_pair_inj (hv 11) (hw 11) he6.
have [hr5 hv10] := itsr_byte_pair_inj (hv 10) (hw 10) ht6_0.
have he5 := itsr_divmod_inj h5 hr5.
rewrite /a5 /b5 in he5.
have [hr4 hv9] := itsr_byte_pair_inj (hv 9) (hw 9) he5.
have he4 := itsr_divmod_inj h4 hr4.
rewrite /a4 /b4 in he4.
have [ht4_0 hv8] := itsr_byte_pair_inj (hv 8) (hw 8) he4.
have [hr3 hv7] := itsr_byte_pair_inj (hv 7) (hw 7) ht4_0.
have he3 := itsr_divmod_inj h3 hr3.
rewrite /a3 /b3 in he3.
have [ht3_0 hv6] := itsr_byte_pair_inj (hv 6) (hw 6) he3.
have [hr2 hv5] := itsr_byte_pair_inj (hv 5) (hw 5) ht3_0.
have he2 := itsr_divmod_inj h2 hr2.
rewrite /a2 /b2 in he2.
have [hr1 hv4] := itsr_byte_pair_inj (hv 4) (hw 4) he2.
have he1 := itsr_divmod_inj h1 hr1.
rewrite /a1 /b1 in he1.
have [ht1_0 hv3] := itsr_byte_pair_inj (hv 3) (hw 3) he1.
have [hr0 hv2] := itsr_byte_pair_inj (hv 2) (hw 2) ht1_0.
have he0 := itsr_divmod_inj h0 hr0.
rewrite /a0 /b0 in he0.
have [hv0 hv1] := itsr_byte_pair_inj (hv 1) (hw 1) he0.
move=> j.
do 17 (case: j => [|j]; first by []).
by [].
Qed.

Lemma itsr_fors_bytes_inj (x y : seq UInt8) :
  base_2b x 13 10 = base_2b y 13 10 ->
  byte_val (nth (uint U8 0) x 16) %% 64 =
    byte_val (nth (uint U8 0) y 16) %% 64 ->
  forall j, j < 17 -> nth (uint U8 0) x j = nth (uint U8 0) y j.
Proof.
rewrite !itsr_fors_digits_pin => hd hp j hj.
apply: byte_val_inj.
apply: (itsr_fors_digits_inj _ _ _ _ hd hp j hj);
  by move=> i; apply: byte_val_lt.
Qed.

Definition itsr_tree (digest : bytes 32) :=
  Z.to_nat (wunsigned (shrincs_itsr_digest digest).1.2).
Definition itsr_leaf (digest : bytes 32) :=
  Z.to_nat (wunsigned (shrincs_itsr_digest digest).2).
Definition itsr_fors (digest : bytes 32) :=
  base_2b (shrincs_itsr_digest digest).1.1 13 10.

Lemma itsr_digest_range digest :
  let: (_, tree, leaf) := shrincs_itsr_digest digest in
  (0 <= wunsigned tree < 2^36)%Z /\ (0 <= wunsigned leaf < 2^9)%Z.
Proof.
rewrite /shrincs_itsr_digest.
cbn zeta.
set t := wunsigned (int_from_bytes U64 (slice digest 17 5)).
set l := wunsigned (int_from_bytes U32 (slice digest 22 2)).
change ((0 <= wunsigned (wrepr U64 (t mod 2^36)) < 2^36)%Z /\
  (0 <= wunsigned (wrepr U32 (l mod 2^9)) < 2^9)%Z).
have ht := Z.mod_pos_bound t (2^36)%Z ltac:(lia).
have hl := Z.mod_pos_bound l (2^9)%Z ltac:(lia).
have ht64 : (0 <= t mod 2^36 < wbase U64)%Z.
{ change (0 <= t mod 2^36 < 2^64)%Z; lia. }
have hl32 : (0 <= l mod 2^9 < wbase U32)%Z.
{ change (0 <= l mod 2^9 < 2^32)%Z; lia. }
rewrite (wunsigned_repr_small ht64) (wunsigned_repr_small hl32).
by split.
Qed.

Lemma itsr_tree_range digest : itsr_tree digest < 2^36.
Proof.
have hr := itsr_digest_range digest.
change ((0 <= wunsigned (shrincs_itsr_digest digest).1.2 < 2^36)%Z /\
  (0 <= wunsigned (shrincs_itsr_digest digest).2 < 2^9)%Z) in hr.
rewrite /itsr_tree.
apply/ltP/Znat.Nat2Z.inj_lt.
rewrite Z_of_nat_expn2 Znat.Z2Nat.id; exact hr.1.1 || exact hr.1.2.
Qed.

Lemma itsr_leaf_range digest : itsr_leaf digest < 512.
Proof.
have hr := itsr_digest_range digest.
change ((0 <= wunsigned (shrincs_itsr_digest digest).1.2 < 2^36)%Z /\
  (0 <= wunsigned (shrincs_itsr_digest digest).2 < 2^9)%Z) in hr.
rewrite /itsr_leaf.
apply/ltP/Znat.Nat2Z.inj_lt.
rewrite Znat.Z2Nat.id; exact hr.2.1 || exact hr.2.2.
Qed.

Definition itsr_tree_bytes (x : Bytes 5) : UInt64 :=
  wrepr U64 (Z.modulo (wunsigned (int_from_bytes U64 x)) (Z.pow 2 36)).
Definition itsr_leaf_bytes (x : Bytes 2) : UInt32 :=
  wrepr U32 (Z.modulo (wunsigned (int_from_bytes U32 x)) (Z.pow 2 9)).

Lemma itsr_tree_bytes_recover (x : Bytes 5) :
  (foldl (fun acc b => acc * 256 + wunsigned b) 0 x =
   Z.of_nat (byte_val (nth (uint U8 0) x 0) %/ 16) * 2^36 +
   wunsigned (itsr_tree_bytes x))%Z.
Proof.
case/tupleP: x => b0 x.
case/tupleP: x => b1 x.
case/tupleP: x => b2 x.
case/tupleP: x => b3 x.
case/tupleP: x => b4 x.
rewrite (tuple0 x).
have h0 := wunsigned_range b0.
have h1 := wunsigned_range b1.
have h2 := wunsigned_range b2.
have h3 := wunsigned_range b3.
have h4 := wunsigned_range b4.
change (wbase U8) with 256%Z in h0, h1, h2, h3, h4.
rewrite /itsr_tree_bytes /int_from_bytes /byte_val.
cbn [foldl nth tnth tval val].
rewrite divnZE // (Znat.Z2Nat.id _ h0.1).
set z := ((((wunsigned b0 * 256 + wunsigned b1) * 256 +
  wunsigned b2) * 256 + wunsigned b3) * 256 + wunsigned b4)%Z.
have hz : (0 <= z < wbase U64)%Z.
{ change (0 <= z < 2^64)%Z; rewrite /z; lia. }
change (z = (wunsigned b0 / 16) * 2^36 +
  wunsigned (wrepr U64 (wunsigned (wrepr U64 z) mod 2^36)))%Z.
rewrite (wunsigned_repr_small hz).
have hm := Z.mod_pos_bound z (2^36)%Z ltac:(lia).
have hm64 : (0 <= z mod 2^36 < wbase U64)%Z.
{ change (0 <= z mod 2^36 < 2^64)%Z; lia. }
rewrite (wunsigned_repr_small hm64).
have hq : (z / 2^36 = wunsigned b0 / 16)%Z.
{ symmetry.
  apply: (Z.div_unique_pos _ _ _
    ((((wunsigned b0 mod 16 * 256 + wunsigned b1) * 256 +
      wunsigned b2) * 256 + wunsigned b3) * 256 + wunsigned b4)%Z).
  - have hmod := Z.mod_pos_bound (wunsigned b0) 16 ltac:(lia).
    lia.
  - have hdiv := Z.div_mod (wunsigned b0) 16 ltac:(lia).
    rewrite /z; lia. }
rewrite -hq.
have hd := Z.div_mod z (2^36)%Z ltac:(lia).
lia.
Qed.

Lemma itsr_leaf_bytes_recover (x : Bytes 2) :
  (foldl (fun acc b => acc * 256 + wunsigned b) 0 x =
   Z.of_nat (byte_val (nth (uint U8 0) x 0) %/ 2) * 2^9 +
   wunsigned (itsr_leaf_bytes x))%Z.
Proof.
case/tupleP: x => b0 x.
case/tupleP: x => b1 x.
rewrite (tuple0 x).
have h0 := wunsigned_range b0.
have h1 := wunsigned_range b1.
change (wbase U8) with 256%Z in h0, h1.
rewrite /itsr_leaf_bytes /int_from_bytes /byte_val.
cbn [foldl nth tnth tval val].
rewrite divnZE // (Znat.Z2Nat.id _ h0.1).
set z := (wunsigned b0 * 256 + wunsigned b1)%Z.
have hz : (0 <= z < wbase U32)%Z.
{ change (0 <= z < 2^32)%Z; rewrite /z; lia. }
change (z = (wunsigned b0 / 2) * 2^9 +
  wunsigned (wrepr U32 (wunsigned (wrepr U32 z) mod 2^9)))%Z.
rewrite (wunsigned_repr_small hz).
have hm := Z.mod_pos_bound z (2^9)%Z ltac:(lia).
have hm32 : (0 <= z mod 2^9 < wbase U32)%Z.
{ change (0 <= z mod 2^9 < 2^32)%Z; lia. }
rewrite (wunsigned_repr_small hm32).
have hq : (z / 2^9 = wunsigned b0 / 2)%Z.
{ symmetry.
  apply: (Z.div_unique_pos _ _ _
    (wunsigned b0 mod 2 * 256 + wunsigned b1)%Z).
  - have hmod := Z.mod_pos_bound (wunsigned b0) 2 ltac:(lia).
    lia.
  - have hdiv := Z.div_mod (wunsigned b0) 2 ltac:(lia).
    rewrite /z; lia. }
rewrite -hq.
have hd := Z.div_mod z (2^9)%Z ltac:(lia).
lia.
Qed.

Lemma itsr_Z_byte_pair_inj a c (b d : UInt8) :
  (a * 256 + wunsigned b = c * 256 + wunsigned d)%Z -> a = c /\ b = d.
Proof.
move=> he.
have hb := wunsigned_range b.
have hd := wunsigned_range d.
change (wbase U8) with 256%Z in hb, hd.
split; first lia.
apply: wunsigned_inj; lia.
Qed.

Lemma itsr_bytes_fold_inj (x y : seq UInt8) :
  size x = size y ->
  foldl (fun acc b => acc * 256 + wunsigned b)%Z 0%Z x =
    foldl (fun acc b => acc * 256 + wunsigned b)%Z 0%Z y -> x = y.
Proof.
move: y.
elim/last_ind: x => [|x b ih] y hs he.
- have hy : y = [::].
  { apply/eqP; by rewrite -size_eq0 -hs. }
  by rewrite hy.
- case/lastP: y hs he => [|y d]; first by rewrite size_rcons.
  rewrite !size_rcons => /succn_inj hs.
  rewrite !foldl_rcons => he.
  have [hp hb] := itsr_Z_byte_pair_inj _ _ _ _ he.
  by rewrite (ih y hs hp) hb.
Qed.

Lemma itsr_tree_bytes_inj (x y : Bytes 5) :
  itsr_tree_bytes x = itsr_tree_bytes y ->
  byte_val (nth (uint U8 0) x 0) %/ 16 =
    byte_val (nth (uint U8 0) y 0) %/ 16 -> x = y.
Proof.
move=> ht hp; apply: val_inj.
apply: itsr_bytes_fold_inj; first by rewrite !size_tuple.
by rewrite !itsr_tree_bytes_recover ht hp.
Qed.

Lemma itsr_leaf_bytes_inj (x y : Bytes 2) :
  itsr_leaf_bytes x = itsr_leaf_bytes y ->
  byte_val (nth (uint U8 0) x 0) %/ 2 =
    byte_val (nth (uint U8 0) y 0) %/ 2 -> x = y.
Proof.
move=> ht hp; apply: val_inj.
apply: itsr_bytes_fold_inj; first by rewrite !size_tuple.
by rewrite !itsr_leaf_bytes_recover ht hp.
Qed.

Lemma itsr_digest_layout (x : bytes 32) :
  tval x = slice x 0 17 ++ slice x 17 5 ++ slice x 22 2 ++ slice x 24 8.
Proof.
transitivity (tval (slice x 0 32)); first by rewrite slice_all.
rewrite (slice_cat x 0 17 15) (slice_cat x 17 5 10)
  (slice_cat x 22 2 8).
by [].
Qed.

Definition itsr_field_space :=
  [the finType of ('I_(2^36) * 'I_512 * 10.-tuple 'I_8192)%type].
Definition itsr_unused_space :=
  [the finType of ('I_64 * 'I_16 * 'I_128 * 8.-tuple byte_fin)%type].

Definition itsr_fields (x : bytes 32) : itsr_field_space :=
  (Ordinal (itsr_tree_range x), Ordinal (itsr_leaf_range x),
    [tuple Ordinal (shrincs_slh_spec_base_digit_bound
      (shrincs_itsr_digest x).1.1 13 10 j) | j < 10]).

Lemma itsr_byte_hi4_range (b : UInt8) : byte_val b %/ 16 < 16.
Proof. by rewrite ltn_divLR // byte_val_lt. Qed.
Lemma itsr_byte_hi7_range (b : UInt8) : byte_val b %/ 2 < 128.
Proof. by rewrite ltn_divLR // byte_val_lt. Qed.

Definition itsr_unused (x : bytes 32) : itsr_unused_space :=
  (Ordinal (ltn_pmod (byte_val (nth (uint U8 0) x 16)) (isT : 0 < 64)),
   Ordinal (itsr_byte_hi4_range (nth (uint U8 0) x 17)),
   Ordinal (itsr_byte_hi7_range (nth (uint U8 0) x 22)), slice x 24 8).

Lemma itsr_fors_size x : size (itsr_fors x) = 10.
Proof. by rewrite /itsr_fors itsr_fors_digits_pin /itsr_fors_digits. Qed.

Lemma itsr_fields_pin x :
  ((itsr_fields x).1.1 : nat) = itsr_tree x /\
  ((itsr_fields x).1.2 : nat) = itsr_leaf x /\
  [seq nat_of_ord i | i <- tval (itsr_fields x).2] = itsr_fors x.
Proof.
split; first by [].
split; first by [].
apply: (@eq_from_nth _ 0); first by rewrite size_map size_tuple itsr_fors_size.
move=> j; rewrite size_map size_tuple => hj.
rewrite (nth_map (inord 0 : 'I_8192)) ?size_tuple //.
rewrite -(tnth_nth _ _ (Ordinal hj)) /itsr_fields tnth_mktuple.
by [].
Qed.

Lemma itsr_fields_unused_inj :
  injective (fun x : bytes 32 => (itsr_fields x, itsr_unused x)).
Proof.
move=> x y he.
have hf := congr1 fst he.
have hu := congr1 snd he.
have ht := congr1 (fun f : itsr_field_space => (f.1.1 : nat)) hf.
have hl := congr1 (fun f : itsr_field_space => (f.1.2 : nat)) hf.
have hd := congr1 (fun f : itsr_field_space => [seq nat_of_ord i | i <- tval f.2]) hf.
rewrite (itsr_fields_pin x).2.2 (itsr_fields_pin y).2.2 in hd.
change (itsr_tree x = itsr_tree y) in ht.
change (itsr_leaf x = itsr_leaf y) in hl.
have hp := congr1 (fun f : itsr_unused_space => (f.1.1.1 : nat)) hu.
have hth := congr1 (fun f : itsr_unused_space => (f.1.1.2 : nat)) hu.
have hlh := congr1 (fun f : itsr_unused_space => (f.1.2 : nat)) hu.
have htail := congr1 (fun f : itsr_unused_space => f.2) hu.
change (byte_val (nth (uint U8 0) x 16) %% 64 =
  byte_val (nth (uint U8 0) y 16) %% 64) in hp.
change (byte_val (nth (uint U8 0) x 17) %/ 16 =
  byte_val (nth (uint U8 0) y 17) %/ 16) in hth.
change (byte_val (nth (uint U8 0) x 22) %/ 2 =
  byte_val (nth (uint U8 0) y 22) %/ 2) in hlh.
change (slice x 24 8 = slice y 24 8) in htail.
have hf17 : slice x 0 17 = slice y 0 17.
{ apply: val_inj.
  apply: (@eq_from_nth _ (uint U8 0)); first by rewrite !size_tuple.
  move=> j; rewrite size_tuple => hj.
  apply: (itsr_fors_bytes_inj _ _ hd _ j hj).
  by rewrite !nth_slice. }
have ht5 : slice x 17 5 = slice y 17 5.
{ apply: itsr_tree_bytes_inj.
  - apply: wunsigned_inj.
    apply: Znat.Z2Nat.inj; try exact: (wunsigned_range _).1.
    exact ht.
  - by rewrite !nth_slice. }
have hl2 : slice x 22 2 = slice y 22 2.
{ apply: itsr_leaf_bytes_inj.
  - apply: wunsigned_inj.
    apply: Znat.Z2Nat.inj; try exact: (wunsigned_range _).1.
    exact hl.
  - by rewrite !nth_slice. }
apply: val_inj.
change (tval x = tval y).
transitivity (slice x 0 17 ++ slice x 17 5 ++ slice x 22 2 ++ slice x 24 8).
- exact: itsr_digest_layout.
- rewrite hf17 ht5 hl2 htail.
  exact: esym (itsr_digest_layout y).
Qed.
