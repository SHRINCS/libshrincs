(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_average

    Exact averaging of conditional witness costs over full digest tapes. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer games.open_pre.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr_union itsr_probability itsr_numeric itsr_occupancy itsr_uniform itsr_fibre
  itsr_coverage_probability itsr_witness_probability itsr_witness_count
  itsr_finite_witness.
From mathcomp Require Import reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import GRing.Theory Num.Theory Order.POrderTheory itsr_numeric.
#[local] Open Scope ring_scope.
#[local] Open Scope set_scope.
Local Opaque drat inv_pow2 Gamma.

Definition itsr_tape_space p q := [the finType of ({ffun 'I_q -> 32.-tuple byte_domain.byte_fin} * {ffun 'I_p -> 32.-tuple byte_domain.byte_fin})%type].
Definition itsr_tape_law p q : {distr (itsr_tape_space p q) / R} := drat (enum (itsr_tape_space p q)).
Lemma full_tapes_nonempty n : (0 < #|[the finType of {ffun 'I_n -> 32.-tuple byte_domain.byte_fin}]|)%nat.
Proof.
apply/card_gt0P; exists [ffun _ => [tuple of nseq 32 (wrepr U8 BinNums.Z0)]].
by [].
Qed.
Lemma average_baseline p q (a : 'I_q) :
 itsr_average (itsr_tape_space p q) (itsr_tape_law p q)
 (fun z => (itsr_fields_covered p setT (itsr_fields (z.1 a)) (itsr_full_fields p z.2))%:R) = Gamma 10 p.
Proof.
rewrite itsr_average_event -itsr_pr_bool -dmarginE itsr_fraction_probability.
have hg (us : {ffun 'I_q -> 32.-tuple byte_domain.byte_fin}) : itsr_fraction [the finType of {ffun 'I_p -> 32.-tuple byte_domain.byte_fin}]
 (fun vs => itsr_fields_covered p setT (itsr_fields (us a)) (itsr_full_fields p vs)) = Gamma 10 p.
{ rewrite -itsr_fraction_probability itsr_Gamma_full_outputs cardsT card_ord; by []. }
by rewrite (itsr_fraction_constant_section _ _ predT _ _ hg) itsr_fractionT ?full_tapes_nonempty // mul1r.
Qed.
Lemma average_full_witness p q (a : 'I_q) (B : {set 'I_q}) (W : {set 'I_10}) s : a \notin B ->
 itsr_average (itsr_tape_space p q) (itsr_tape_law p q)
 (fun z => (full_witness p q z.1 z.2 a B W s)%:R) = inv_pow2 45 ^+ #|B| * inv_pow2 13 ^+ #|W| * Gamma (10 - #|W|) p.
Proof.
move=>ha; rewrite itsr_average_event -itsr_pr_bool -dmarginE.
exact: itsr_full_witness_probability q p a B W (itsr_extend q a B W s) ha (itsr_extend_ne q a B W s ha).
Qed.
Lemma itsr_averageZr (X : finType) (mu : {distr X / R}) c f :
 itsr_average X mu (fun x => f x * c) = itsr_average X mu f * c.
Proof.
rewrite /itsr_average big_distrl; apply:eq_bigr=>x _; by rewrite mulrA.
Qed.
