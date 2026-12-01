(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_uniform

    The parser has exactly 2^81 full-output preimages at every field value.
    Its joint field law is uniform, with independent discarded bits. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.open_pre.
From Shrincs.internal.ssprove.lib.toolkit Require Import byte_sampling.
From Shrincs.internal.ssprove.rom Require Import itsr_fibre itsr_numeric.
From Shrincs Require Import games schemes.
From mathcomp Require Import reals distr realsum.

Lemma itsr_power_count (a b c d : nat) :
  ((expn 2 a * expn 2 b) * expn (expn 2 c) d =
    expn 2 (a + b + c*d))%nat.
Proof. by rewrite -expnM -!expnD. Qed.
Lemma itsr_power_count4 (a b c d e : nat) :
  (((expn 2 a * expn 2 b) * expn 2 c) * expn (expn 2 d) e =
    expn 2 (a + b + c + d*e))%nat.
Proof. by rewrite -expnM -!expnD. Qed.

Lemma itsr_fields_card : #|itsr_field_space| = (2^175)%nat.
Proof.
rewrite /itsr_field_space !card_prod card_tuple !card_ord.
change (((2^36 * 2^9) * (2^13)^10)%nat = (2^175)%nat).
exact: (itsr_power_count 36 9 13 10).
Qed.

Lemma itsr_unused_card : #|itsr_unused_space| = (2^81)%nat.
Proof.
rewrite /itsr_unused_space !card_prod !card_ord card_bytes.
change ((((2^6 * 2^4) * 2^7) * (2^8)^8)%nat = (2^81)%nat).
exact: (itsr_power_count4 6 4 7 8 8).
Qed.

Lemma itsr_bytes_fields_card :
  #|{: 32.-tuple byte_fin}| = #|{: itsr_field_space * itsr_unused_space}|.
Proof.
rewrite card_bytes card_prod itsr_fields_card itsr_unused_card.
change (((2^8)^32)%nat = (2^175 * 2^81)%nat).
transitivity (2^256)%nat.
- exact: esym (expnM 2 8 32).
- exact: (expnD 2 175 81).
Qed.

Lemma itsr_fields_unused_bij :
  bijective (fun x : bytes 32 => (itsr_fields x, itsr_unused x)).
Proof.
apply: (@inj_card_bij [the finType of 32.-tuple byte_fin]
  [the finType of itsr_field_space * itsr_unused_space]
  (fun x => (itsr_fields x, itsr_unused x)) itsr_fields_unused_inj).
by rewrite itsr_bytes_fields_card.
Qed.

Lemma itsr_fields_fibre_card (f : itsr_field_space) :
  #|[pred x : 32.-tuple byte_fin | itsr_fields x == f]| = (2^81)%nat.
Proof.
pose encode := fun x : 32.-tuple byte_fin => (itsr_fields x, itsr_unused x).
have ho : forall z, z \in codom encode.
{ case: itsr_fields_unused_bij => decode hL hR z.
  apply/codomP; exists (decode z); exact: esym (hR z). }
have hc := @card_preim [the finType of 32.-tuple byte_fin]
  [the finType of itsr_field_space * itsr_unused_space]
  encode itsr_fields_unused_inj [pred z | z.1 == f].
change (#|[pred x : 32.-tuple byte_fin | itsr_fields x == f]| =
  #|[predI codom encode & [pred z | z.1 == f]]|) in hc.
rewrite hc -itsr_unused_card.
transitivity #|[pred z : itsr_field_space * itsr_unused_space |
  (z.1 \in pred1 f) && (z.2 \in predT)]|.
- apply: eq_card => z.
  by rewrite !inE ho andTb andbT.
- by rewrite cardX card1 mul1n.
Qed.
