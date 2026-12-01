(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_coverage_probability

    The exact Gamma probability for any subset of the ten FORS coordinates.
    The samples are full byte32 digests; only the event forgets unused bits. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import byte_sampling.
From Shrincs.internal.ssprove.rom Require Import
  itsr_fibre itsr_uniform itsr_numeric itsr_occupancy itsr_parser itsr_coverage.
From Shrincs Require Import spec games schemes.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Definition itsr_instance_space :=
  [the finType of ('I_(2^36) * 'I_512)%type].

Lemma itsr_instance_card : #|itsr_instance_space| = expn 2 45.
Proof.
rewrite /itsr_instance_space card_prod !card_ord.
change ((expn 2 36 * expn 2 9)%nat = expn 2 45).
exact: esym (expnD 2 36 9).
Qed.

Definition itsr_shrincs_table (p : nat) := itsr_table_space
  [the finType of 'I_p] [the finType of 'I_10] itsr_instance_space
  [the finType of 'I_8192].

Lemma itsr_Gamma_table (p : nat) (D : {set 'I_10}) (h : itsr_instance_space)
    (u : 'I_10 -> 'I_8192) :
  itsr_fraction (itsr_shrincs_table p)
    (itsr_table_covered [the finType of 'I_p] [the finType of 'I_10]
      itsr_instance_space [the finType of 'I_8192] D h u) =
  shrincs_itsr_bound.Gamma #|D| p.
Proof.
have hx : (0 < #|[the finType of 'I_8192]|)%nat.
{ change (0 < #|'I_8192|)%nat; rewrite card_ord.
  change (0 < expn 2 13)%nat; by rewrite expn_gt0. }
rewrite (itsr_table_occupancy _ _ _ _ D h u hx).
rewrite !card_ord itsr_instance_card /shrincs_itsr_bound.Gamma big_mkord.
by [].
Qed.

Definition itsr_transpose p (vs : {ffun 'I_p -> itsr_field_space}) :
    itsr_shrincs_table p :=
  ([ffun i => (vs i).1], [ffun j => [ffun i => tnth (vs i).2 j]]).
Definition itsr_untranspose p (z : itsr_shrincs_table p) :
    {ffun 'I_p -> itsr_field_space} :=
  [ffun i => (z.1 i, [tuple z.2 j i | j < 10])].

Lemma itsr_transposeK p : cancel (itsr_transpose p) (itsr_untranspose p).
Proof.
move=> vs; apply/ffunP=> i.
rewrite /itsr_untranspose /itsr_transpose !ffunE /=.
rewrite [RHS](surjective_pairing (vs i)).
congr (_, _).
apply: eq_from_tnth => j.
by rewrite tnth_mktuple !ffunE.
Qed.

Lemma itsr_untransposeK p : cancel (itsr_untranspose p) (itsr_transpose p).
Proof.
move=> [hs cs].
rewrite /itsr_transpose /itsr_untranspose.
congr (_, _).
- apply/ffunP=> i; by rewrite !ffunE.
- apply/ffunP=> j; apply/ffunP=> i.
  by rewrite !ffunE /= tnth_mktuple.
Qed.

Definition itsr_fields_covered p (D : {set 'I_10}) (u : itsr_field_space)
    (vs : {ffun 'I_p -> itsr_field_space}) :=
  [forall j, (j \in D) ==>
    [exists i, ((vs i).1 == u.1) && (tnth (vs i).2 j == tnth u.2 j)]].

Lemma itsr_transpose_coverage p (D : {set 'I_10}) (u : itsr_field_space)
    (vs : {ffun 'I_p -> itsr_field_space}) :
  itsr_table_covered [the finType of 'I_p] [the finType of 'I_10]
    itsr_instance_space [the finType of 'I_8192] D u.1 (tnth u.2)
    (itsr_transpose p vs) = itsr_fields_covered p D u vs.
Proof.
rewrite /itsr_table_covered /itsr_fixed_coverage /itsr_fields_covered itsr_familyE.
apply: eq_forallb => j.
case hj: (j \in D); last by [].
rewrite itsr_hitE /=.
apply: eq_existsb => i.
by rewrite inE /itsr_transpose /= !ffunE.
Qed.

Lemma itsr_Gamma_fields p (D : {set 'I_10}) (u : itsr_field_space) :
  itsr_fraction [the finType of {ffun 'I_p -> itsr_field_space}]
    (itsr_fields_covered p D u) = shrincs_itsr_bound.Gamma #|D| p.
Proof.
have hb : bijective (itsr_transpose p).
{ exists (itsr_untranspose p);
    [exact: itsr_transposeK | exact: itsr_untransposeK]. }
have he := itsr_fraction_bij _ _ _ hb
  (itsr_table_covered [the finType of 'I_p] [the finType of 'I_10]
    itsr_instance_space [the finType of 'I_8192] D u.1 (tnth u.2)).
rewrite itsr_Gamma_table in he.
rewrite -he.
apply: itsr_fraction_eq => vs.
exact: esym (itsr_transpose_coverage p D u vs).
Qed.

Definition itsr_full_fields p (vs : {ffun 'I_p -> 32.-tuple byte_fin}) :=
  [ffun i => itsr_fields (vs i)].

Lemma itsr_full_fields_uniform p :
  dmargin (itsr_full_fields p)
    (drat (enum [the finType of {ffun 'I_p -> 32.-tuple byte_fin}]) :
      {distr {ffun 'I_p -> 32.-tuple byte_fin} / R}) =
  (drat (enum [the finType of {ffun 'I_p -> itsr_field_space}]) :
    {distr {ffun 'I_p -> itsr_field_space} / R}).
Proof.
apply: itsr_function_image_uniform.
rewrite -itsr_output_uniform.
exact: itsr_fields_uniform.
Qed.

Lemma itsr_margin_comp (X Y Z : choiceType) (f : X -> Y) (g : Y -> Z)
    (mu : {distr X / R}) : dmargin g (dmargin f mu) = dmargin (g \o f) mu.
Proof. by rewrite dmarginE dlet_dmargin_ext -dmarginE. Qed.

Lemma itsr_Gamma_full_outputs p (D : {set 'I_10}) (u : itsr_field_space) :
  dmargin (fun vs => itsr_fields_covered p D u (itsr_full_fields p vs))
    (drat (enum [the finType of {ffun 'I_p -> 32.-tuple byte_fin}]) :
      {distr {ffun 'I_p -> 32.-tuple byte_fin} / R}) true =
  shrincs_itsr_bound.Gamma #|D| p.
Proof.
rewrite -itsr_margin_comp itsr_full_fields_uniform itsr_fraction_probability.
exact: itsr_Gamma_fields.
Qed.

Definition itsr_instance_nat (h : itsr_instance_space) :=
  ((h.1 : nat) * 512 + (h.2 : nat))%nat.

Lemma itsr_instance_nat_inj : injective itsr_instance_nat.
Proof.
move=> [xt xl] [yt yl] he.
have hq := congr1 (fun n : nat => (n %/ 512)%nat) he.
have hr := congr1 (fun n : nat => (n %% 512)%nat) he.
rewrite /itsr_instance_nat /= !divnMDl // !divn_small ?ltn_ord // in hq.
rewrite !addn0 in hq.
rewrite /itsr_instance_nat /= !modnMDl !modn_small ?ltn_ord // in hr.
congr (_, _); exact: val_inj.
Qed.

Definition itsr_coordinates_of_fields (u : itsr_field_space) : itsr_digest :=
  (itsr_instance_nat u.1, [seq nat_of_ord i | i <- tval u.2]).

Lemma itsr_coordinate_fields_pin x :
  itsr_coordinates_of_fields (itsr_fields x) = shrincs_itsr_coordinates x.
Proof.
rewrite /itsr_coordinates_of_fields (itsr_fields_pin x).2.2.
change (((itsr_tree x * 512 + itsr_leaf x)%nat, itsr_fors x) =
  shrincs_itsr_coordinates x).
rewrite /itsr_tree /itsr_leaf /itsr_fors /shrincs_itsr_coordinates.
by case: (shrincs_itsr_digest x) => [[md tree] leaf].
Qed.

Lemma itsr_field_nth (u : itsr_field_space) (j : 'I_10) :
  nth 0%nat [seq nat_of_ord i | i <- tval u.2] j = nat_of_ord (tnth u.2 j).
Proof.
rewrite (nth_map (inord 0 : 'I_8192)) ?size_tuple ?ltn_ord //.
by rewrite -(tnth_nth _ _ j).
Qed.

Lemma itsr_match_fields (u v : itsr_field_space) (j : 'I_10) :
  itsr_match (itsr_coordinates_of_fields u) (itsr_coordinates_of_fields v) j =
  ((v.1 == u.1) && (tnth v.2 j == tnth u.2 j)).
Proof.
rewrite /itsr_match /itsr_coordinate /itsr_coordinates_of_fields /=.
rewrite (inj_eq itsr_instance_nat_inj) !itsr_field_nth.
by rewrite eqE.
Qed.

Lemma itsr_covered_fields p (u : itsr_field_space)
    (vs : {ffun 'I_p -> itsr_field_space}) :
  itsr_covered 10 (itsr_coordinates_of_fields u)
    [seq itsr_coordinates_of_fields (vs i) | i <- enum 'I_p] =
  itsr_fields_covered p setT u vs.
Proof.
apply/idP/idP.
- move/allP=> hc; apply/forallP=> j.
  rewrite inE /=.
  have hj : (j : nat) \in iota 0 10 by rewrite mem_iota leq0n add0n ltn_ord.
  have /hasP [v /mapP [i hi ->] hm] := hc j hj.
  apply/existsP; exists i.
  by move: hm; rewrite itsr_match_fields.
- move/forallP=> hc; apply/allP=> j.
  rewrite mem_iota leq0n add0n /= => hj.
  have hh := hc (Ordinal hj).
  rewrite inE /= in hh.
  have /existsP [i hm] := hh.
  apply/hasP; exists (itsr_coordinates_of_fields (vs i)).
  + apply/mapP; exists i; first exact: mem_enum.
    by [].
  + rewrite (itsr_match_fields u (vs i) (Ordinal hj)); exact hm.
Qed.

Lemma itsr_covered_full_fields p (x : bytes 32)
    (vs : {ffun 'I_p -> 32.-tuple byte_fin}) :
  itsr_covered 10 (shrincs_itsr_coordinates x)
    [seq shrincs_itsr_coordinates (vs i) | i <- enum 'I_p] =
  itsr_fields_covered p setT (itsr_fields x) (itsr_full_fields p vs).
Proof.
rewrite -(itsr_covered_fields p (itsr_fields x) (itsr_full_fields p vs))
  itsr_coordinate_fields_pin.
congr (itsr_covered _ _ _).
apply: eq_map => i.
by rewrite /itsr_full_fields ffunE itsr_coordinate_fields_pin.
Qed.

Lemma itsr_Gamma_coverage p (x : bytes 32) :
  dmargin (fun vs : {ffun 'I_p -> 32.-tuple byte_fin} =>
    itsr_covered 10 (shrincs_itsr_coordinates x)
      [seq shrincs_itsr_coordinates (vs i) | i <- enum 'I_p])
    (drat (enum [the finType of {ffun 'I_p -> 32.-tuple byte_fin}]) :
      {distr {ffun 'I_p -> 32.-tuple byte_fin} / R}) true =
  shrincs_itsr_bound.Gamma 10 p.
Proof.
have he : (fun vs : {ffun 'I_p -> 32.-tuple byte_fin} =>
    itsr_covered 10 (shrincs_itsr_coordinates x)
      [seq shrincs_itsr_coordinates (vs i) | i <- enum 'I_p]) =
    (fun vs => itsr_fields_covered p setT (itsr_fields x) (itsr_full_fields p vs)).
{ apply functional_extensionality => vs; exact: itsr_covered_full_fields. }
by rewrite he itsr_Gamma_full_outputs cardsT card_ord.
Qed.
