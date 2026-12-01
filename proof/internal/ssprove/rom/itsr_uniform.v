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

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Lemma itsr_output_uniform : Pr_fst (kh_dN shrincs_itsr_khf) =
  (drat (enum [the finType of 32.-tuple byte_fin]) :
    {distr (32.-tuple byte_fin) / R}).
Proof.
apply: distr_ext => x; rewrite uniform_finite_point card_bytes.
exact: (sample_tuple_byte_uniform dByte byte_sampler_uniform dBytes erefl
  (fun _ => erefl) 32 x).
Qed.

Lemma itsr_fields_uniform_point (f : itsr_field_space) :
  dmargin itsr_fields (Pr_fst (kh_dN shrincs_itsr_khf)) f =
    shrincs_itsr_bound.inv_pow2 175.
Proof.
rewrite itsr_output_uniform.
rewrite (@uniform_image_point [the finType of 32.-tuple byte_fin]
  itsr_field_space itsr_fields f).
rewrite /fiber_size itsr_fields_fibre_card card_bytes.
have hp (a b : nat) :
    ((expn 2 a)%:R / (expn 2 (a+b))%:R : R) = shrincs_itsr_bound.inv_pow2 b.
{ rewrite /shrincs_itsr_bound.inv_pow2 expnD natrM invfM mulrA divff ?mul1r //.
  by rewrite pnatr_eq0 expn_eq0. }
have hc : expn 256 32 = expn 2 (81+175).
{ exact: esym (expnM 2 8 32). }
by rewrite hc hp.
Qed.

Lemma itsr_fields_uniform :
  dmargin itsr_fields (Pr_fst (kh_dN shrincs_itsr_khf)) =
    (drat (enum itsr_field_space) : {distr itsr_field_space / R}).
Proof.
apply: distr_ext => f.
by rewrite itsr_fields_uniform_point uniform_finite_point itsr_fields_card.
Qed.

(** The second component is the complete digest, including all unused bits. *)
Lemma itsr_full_output_deferral :
  (\dlet_(x <- Pr_fst (kh_dN shrincs_itsr_khf)) dunit (itsr_fields x, x)) =
  (\dlet_(f <- (drat (enum itsr_field_space) : {distr itsr_field_space / R}))
    \dlet_(x <- (drat (@dspr.fiber [the finType of 32.-tuple byte_fin]
      itsr_field_space itsr_fields f) : {distr (32.-tuple byte_fin) / R}))
      dunit (f, x)).
Proof.
have h := fiber_resample_joint [the finType of 32.-tuple byte_fin]
  itsr_field_space itsr_fields.
rewrite -itsr_output_uniform itsr_fields_uniform in h.
exact h.
Qed.
