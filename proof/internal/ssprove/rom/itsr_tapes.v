(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_tapes

    Independent full-output digest tapes. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer games.open_pre.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability sample_seq byte_sampling fill_avoid fill_exchange.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_state itsr_slots itsr_slot_kernel
  itsr_uniform itsr_occupancy itsr_coverage_probability.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_state
  itsr_slot_kernel GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Module itsr_tapes.

Fixpoint tape_tuple n : raw_code (chTuple (kh_N shrincs_itsr_khf) n) :=
  match n with
  | 0%nat => ret (nil_tuple (kh_N shrincs_itsr_khf))
  | n'.+1 => y ← kh_dN shrincs_itsr_khf ;; ys ← tape_tuple n' ;; ret (cons_tuple y ys)
  end.

#[export] Instance tape_tuple_valid n : ValidCode emptym emptym (tape_tuple n).
Proof. exact: (sample_tuple_valid _ _ tape_tuple erefl (fun _ => erefl) n). Qed.

Lemma tape_tuple_uniform n :
  Pr_fst (tape_tuple n) =
  (drat (enum [the finType of n.-tuple (32.-tuple byte_fin)]) :
    {distr (n.-tuple (32.-tuple byte_fin)) / Axioms.R}).
Proof.
apply: distr_ext => ys.
rewrite -(tuple_sampler_point _ _ _ (tape_tuple_valid n) ys).
rewrite (sample_tuple_to_seq _ _ tape_tuple erefl (fun _ => erefl))
  sample_seq_point size_tuple eqxx.
under eq_bigr do rewrite itsr_output_uniform uniform_finite_point.
rewrite big_const_seq count_predT size_tuple iter_mulr_1 exprVn.
by rewrite uniform_finite_point (card_tuple n [the finType of 32.-tuple byte_fin]) natrX.
Qed.

Lemma uniform_bij (X Y : finType) (f : X -> Y) : bijective f ->
  dmargin f (drat (enum X) : {distr X / Axioms.R}) =
  (drat (enum Y) : {distr Y / Axioms.R}).
Proof.
move=> hb; apply: distr_ext => y.
rewrite uniform_image_point.
change (itsr_fraction X (fun x => f x == y) =
  (drat (enum Y) : {distr Y / Axioms.R}) y).
rewrite (itsr_fraction_bij X Y f hb (pred1 y)).
by rewrite /itsr_fraction card1 uniform_finite_point div1r.
Qed.

End itsr_tapes.
