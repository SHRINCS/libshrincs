(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.slh.bridge.digest

    The literal digest parser produces bounded coordinates for every SHA
    output. The base conversion maintains a bounded bit accumulator. *)

From mathcomp Require Import boot algebra word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt PeanoNat Bool Lia.
From Shrincs Require Import spec.
From Shrincs.internal.ssprove Require Import shape.

Set Implicit Arguments.
Unset Strict Implicit.
Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".

Lemma shrincs_slh_spec_digest_range R pk root message :
  let: (_, tree, leaf) := slh_dsa_digest_message R pk root message in
  (0 <= wunsigned tree < 2^36)%Z /\ (0 <= wunsigned leaf < 2^9)%Z.
Proof.
rewrite /slh_dsa_digest_message.
cbn zeta.
set t := wunsigned (int_from_bytes U64 (slice (H_msg_sl R pk root message)
  FORS_DIGEST_SIZE SPHX_DIGEST_TREE_INDEX_SIZE)).
set l := wunsigned (int_from_bytes U32 (slice (H_msg_sl R pk root message)
  (FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE) SPHX_DIGEST_LEAF_INDEX_SIZE)).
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

(* The refill count of one base_2b iteration covers the [b] bits it consumes. *)
Lemma shrincs_slh_spec_refill_covers (b bits : nat) :
  b <= bits + 8 * ceildiv (if b > bits then b - bits else 0) 8.
Proof.
have -> : (if b > bits then b - bits else 0) = b - bits.
{ case: (ltnP bits b) => // hb; apply/esym/eqP; by rewrite subn_eq0. }
rewrite /ceildiv.
have hr := ltn_pmod (b - bits + 8 - 1) (isT : 0 < 8).
have he := divn_eq (b - bits + 8 - 1) 8.
move: hr he; move: ((b - bits + 8 - 1) %/ 8) ((b - bits + 8 - 1) %% 8) => q r.
move=> /ltP hr he; apply/leP.
rewrite !(addnE, subnE, mulnE) in he; rewrite !(addnE, mulnE).
lia.
Qed.

Lemma shrincs_slh_spec_fill_range (v : nat -> nat) (s : seq nat) j bits total :
  (forall i, v i < 256) -> total < expn 2 bits ->
  let: (_, bits', total') :=
    foldl (fun '(j, bits, total) (_ : nat) => (j + 1, bits + 8, total * expn 2 8 + v j))
      (j, bits, total) s in
  bits' = bits + 8 * size s /\ total' < expn 2 bits'.
Proof.
move=> hv.
elim: s j bits total => [|x s ih] j bits total htot /=.
- by rewrite muln0 addn0.
- have htot' : total * expn 2 8 + v j < expn 2 (bits + 8).
  { rewrite expnD.
    have hvj := hv j.
    move/ltP: htot => htot.
    move/ltP: hvj => hvj.
    apply/ltP.
    change (total * 256 + v j < (expn 2 bits) * 256)%coq_nat.
    rewrite !addnE !mulnE.
    lia. }
  have := ih (j + 1) (bits + 8) (total * expn 2 8 + v j) htot'.
  case: (foldl _ _ _) => [[j' bits'] total'] [-> htot''].
  split; last exact htot''.
  rewrite !addnE !mulnE; lia.
Qed.

Definition shrincs_slh_spec_base_range b (state : seq nat * nat * nat * nat) :=
  let: (digits, _, bits, total) := state in
  all (fun d => d < expn 2 b) digits /\ total < expn 2 bits.

Lemma shrincs_slh_spec_base_step_range v b state k :
  (forall i, v i < 256) -> shrincs_slh_spec_base_range b state ->
  shrincs_slh_spec_base_range b (base_2b_step v b state k).
Proof.
move=> hv.
case: state => [[[digits j] bits] total] [hd ht].
rewrite /base_2b_step.
have hf := @shrincs_slh_spec_fill_range v
  (iota 0 (ceildiv (if b > bits then b - bits else 0) 8)) j bits total hv ht.
case he: (foldl _ _ _) => [[j' bits'] total'].
rewrite he in hf.
move: hf => [hbits ht'].
have hb : b <= bits'.
{ rewrite hbits size_iota; exact: shrincs_slh_spec_refill_covers. }
change (all (fun d => d < expn 2 b)
  (set_nth 0 digits k (total' %/ expn 2 (bits' - b))) /\
  total' %% expn 2 (bits' - b) < expn 2 (bits' - b)).
have hpos : 0 < expn 2 (bits' - b) by rewrite expn_gt0.
split; last exact: ltn_pmod _ hpos.
have hnew : total' %/ expn 2 (bits' - b) < expn 2 b.
{ by rewrite ltn_divLR // -expnD addnC subnK. }
apply/(all_nthP 0) => i hi.
rewrite nth_set_nth.
change ((if i == k then total' %/ expn 2 (bits' - b) else nth 0 digits i) < expn 2 b).
case: ifP => hik; first exact hnew.
case: (ltnP i (size digits)) => hid.
- exact: (elimT (all_nthP 0) hd i hid).
- by rewrite nth_default // expn_gt0.
Qed.

Lemma shrincs_slh_spec_base_fold_range v b js state :
  (forall i, v i < 256) -> shrincs_slh_spec_base_range b state ->
  shrincs_slh_spec_base_range b (foldl (base_2b_step v b) state js).
Proof.
move=> hv.
elim: js state => [|j js ih] state hs; first exact hs.
apply: ih.
exact: shrincs_slh_spec_base_step_range hv hs.
Qed.

Lemma shrincs_slh_spec_base_range_all message b count :
  all (fun d => d < expn 2 b) (base_2b message b count).
Proof.
rewrite base_2bE.
have hv : forall i,
  (if i < size message then byte_val (nth (uint U8 0) message i) else 0) < 256.
{ move=> i; case: ifP => _ //; exact: byte_val_lt. }
have hs : shrincs_slh_spec_base_range b (nseq count 0, 0, 0, 0).
{ split; last by [].
  by rewrite all_nseq expn_gt0 /= orbT. }
have hf := shrincs_slh_spec_base_fold_range (iota 0 count) hv hs.
case he: (foldl _ _ _) => [[[digits j] bits] total].
rewrite he in hf.
exact hf.1.
Qed.

Lemma shrincs_slh_spec_base_digit_bound message b count i :
  nth 0 (base_2b message b count) i < expn 2 b.
Proof.
case: (ltnP i (size (base_2b message b count))) => hi.
- exact: (elimT (all_nthP 0) (shrincs_slh_spec_base_range_all message b count) i hi).
- by rewrite nth_default // expn_gt0.
Qed.
