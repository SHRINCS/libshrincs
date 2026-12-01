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

Lemma tape_sequence_uniform n :
  Pr_fst (sample_seq (kh_dN shrincs_itsr_khf) n) =
  dmargin (fun f : {ffun 'I_n -> 32.-tuple byte_fin} => tval (tuple_of_finfun f))
    (drat (enum [the finType of {ffun 'I_n -> 32.-tuple byte_fin}]) :
      {distr {ffun 'I_n -> 32.-tuple byte_fin} / Axioms.R}).
Proof.
rewrite -(sample_tuple_to_seq _ _ tape_tuple erefl (fun _ => erefl)) Pr_fst_bind.
under eq_dlet do rewrite Pr_fst_ret.
change (dmargin (fun ys => tval ys) (Pr_fst (tape_tuple n)) =
  dmargin (fun f : {ffun 'I_n -> 32.-tuple byte_fin} => tval (tuple_of_finfun f))
    (drat (enum [the finType of {ffun 'I_n -> 32.-tuple byte_fin}]) :
      {distr {ffun 'I_n -> 32.-tuple byte_fin} / Axioms.R})).
have hb : bijective (@tuple_of_finfun (32.-tuple byte_fin) n).
{ exists finfun_of_tuple; [exact: tuple_of_finfunK | exact: finfun_of_tupleK]. }
rewrite tape_tuple_uniform -(uniform_bij _ _ _ hb).
by rewrite itsr_margin_comp.
Qed.

Lemma complete_empty (K D : choice_type) (d : dist D) js :
  itsr_complete_map K D d js emptym = Pr_fst (fill_code d js emptym).
Proof.
rewrite /itsr_complete_map.
have he : itsr_missing_slots K D js emptym = js.
{ rewrite /itsr_missing_slots.
  transitivity [seq j <- js | true]; last exact: filter_predT.
  apply: eq_filter => j; by rewrite domm0 in_fset0. }
rewrite he dmarginE.
under eq_dlet do rewrite union0m.
apply: distr_ext => z; exact: dlet_dunit_id.
Qed.

Definition pack_tape p q (us : {ffun 'I_q -> 32.-tuple byte_fin})
    (vs : {ffun 'I_p -> 32.-tuple byte_fin}) : chMap slot (kh_N shrincs_itsr_khf) :=
  foldl (fun m kv => setm m kv.1 kv.2) emptym
    (zip (all_slots p q) (tval (tuple_of_finfun us) ++ tval (tuple_of_finfun vs))).

Lemma initial_tape_law p q :
  itsr_complete_map slot (kh_N shrincs_itsr_khf) (kh_dN shrincs_itsr_khf)
    (all_slots p q) emptym =
  \dlet_(us <- (drat (enum [the finType of {ffun 'I_q -> 32.-tuple byte_fin}]) :
    {distr {ffun 'I_q -> 32.-tuple byte_fin} / Axioms.R}))
  \dlet_(vs <- (drat (enum [the finType of {ffun 'I_p -> 32.-tuple byte_fin}]) :
    {distr {ffun 'I_p -> 32.-tuple byte_fin} / Axioms.R})) dunit (pack_tape p q us vs).
Proof.
rewrite complete_empty /fill_code Pr_fst_bind.
under eq_dlet do rewrite Pr_fst_ret.
have hs : size (all_slots p q) = (q+p)%nat
  by rewrite /all_slots size_cat !size_map !size_iota.
rewrite hs sample_seq_cat Pr_fst_bind dlet_dlet_ext.
rewrite tape_sequence_uniform dlet_dmargin_ext.
apply: eq_dlet => us.
rewrite Pr_fst_bind dlet_dlet_ext.
under eq_dlet do rewrite Pr_fst_ret dlet_unit_ext.
rewrite tape_sequence_uniform dlet_dmargin_ext.
by [].
Qed.

End itsr_tapes.
