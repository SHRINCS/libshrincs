(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_witness_probability

    Exact digest constraints for one fixed missing-coordinate witness. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.open_pre.
From Shrincs.internal.ssprove.lib.toolkit Require Import byte_sampling.
From Shrincs.internal.ssprove.rom Require Import
  itsr_occupancy itsr_surjections itsr_coverage_probability itsr_fibre itsr_numeric.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.
#[local] Open Scope set_scope.

Lemma itsr_fraction_equal_on (I X : finType) (S : {set I}) (x : X) :
  itsr_fraction [the finType of {ffun I -> X}]
    (fun f => f \in family (fun i => if i \in S then pred1 x else predT)) =
  (#|X|)%:R^-1 ^+ #|S|.
Proof.
have hx : (0 < #|X|)%nat by apply/card_gt0P; exists x.
rewrite itsr_fraction_family.
transitivity (\prod_(i : I) (if i \in S then (#|X|)%:R^-1 else 1) : R).
- apply: eq_bigr => i _; case: (i \in S).
  + exact: itsr_fraction1.
  + exact: itsr_fractionT.
- by rewrite -big_mkcond prodr_const.
Qed.

Lemma itsr_fraction_product_general (X Y : finType) (P : X -> Y -> bool) :
  itsr_fraction [the finType of (X * Y)%type] (fun z => P z.1 z.2) =
  (\sum_(x : X) itsr_fraction Y (P x)) / (#|X|)%:R.
Proof.
rewrite /itsr_fraction itsr_card_product_sum card_prod natrM natr_sum.
rewrite mulr_suml invfM.
rewrite [RHS]mulr_suml.
apply: eq_bigr => x _.
by rewrite mulrA mulrAC.
Qed.

Definition itsr_copy_on (I X : finType) (a : I) (S : {set I})
    (f : {ffun I -> X}) :=
  f \in family (fun i => if i \in S then pred1 (f a) else predT).

Lemma itsr_copy_on_anchor (I X : finType) (a : I) (S : {set I}) (x : X)
    (f : {ffun I -> X}) :
  (f a == x) && itsr_copy_on I X a S f =
  (f \in family (fun i => if i \in a |: S then pred1 x else predT)).
Proof.
apply/idP/idP.
- move/andP=> [/eqP ha /familyP hf]; apply/familyP=> i.
  rewrite !inE.
  case hi : (i == a).
  + by rewrite (eqP hi) ha /= inE eqxx.
  + have := hf i; by case: (i \in S); rewrite ?ha.
- move/familyP=> hf; apply/andP; split.
  + have := hf a; by rewrite !inE eqxx.
  + apply/familyP=> i.
    case hi : (i \in S); last by [].
    have ha := hf a; rewrite !inE eqxx in ha.
    have := hf i; rewrite !inE hi orbT.
    by rewrite (eqP ha).
Qed.

Lemma itsr_fraction_copy_on (I X : finType) (a : I) (S : {set I}) :
  (0 < #|X|)%nat -> a \notin S ->
  itsr_fraction [the finType of {ffun I -> X}] (itsr_copy_on I X a S) =
  (#|X|)%:R^-1 ^+ #|S|.
Proof.
move=> hx ha.
have hn : ((#|X|)%:R : R) != 0 by rewrite pnatr_eq0 -lt0n.
rewrite (itsr_fraction_partition _ X (fun f : {ffun I -> X} => f a)).
under eq_bigr => x _.
  have he : (fun f : {ffun I -> X} => (f a == x) && itsr_copy_on I X a S f) =1
      (fun f => f \in family (fun i => if i \in a |: S then pred1 x else predT))
    by move=> f; exact: itsr_copy_on_anchor.
  rewrite (itsr_fraction_eq _ _ _ he) itsr_fraction_equal_on cardsU1
    (negbTE ha) add1n.
over.
rewrite sumr_const -mulr_natl exprS.
by rewrite mulrA mulfV // mul1r.
Qed.

Definition itsr_direct_witness (I J H X : finType) (a : I) (B : {set I})
    (W : {set J}) (sigma : J -> I) (z : itsr_table_space I J H X) :=
  itsr_copy_on I H a B z.1 &&
  (z.2 \in family (fun j =>
    if j \in W then itsr_copy_on I X a [set sigma j] else predT)).

Lemma itsr_fraction_direct_witness (I J H X : finType) (a : I) (B : {set I})
    (W : {set J}) (sigma : J -> I) :
  (0 < #|H|)%nat -> (0 < #|X|)%nat -> a \notin B ->
  (forall j, j \in W -> sigma j != a) ->
  itsr_fraction (itsr_table_space I J H X)
    (itsr_direct_witness I J H X a B W sigma) =
  (#|H|)%:R^-1 ^+ #|B| * (#|X|)%:R^-1 ^+ #|W|.
Proof.
move=> hh hx ha hs.
rewrite /itsr_direct_witness itsr_fraction_product itsr_fraction_copy_on //.
congr (_ * _).
rewrite itsr_fraction_family.
have hfun : (0 < #|[the finType of {ffun I -> X}]|)%nat.
{ change (0 < #|{ffun I -> X}|)%nat; by rewrite card_ffun expn_gt0 hx. }
transitivity (\prod_(j : J) (if j \in W then (#|X|)%:R^-1 else 1) : R).
- apply: eq_bigr => j _; case hj : (j \in W).
  + have hjn : a \notin [set sigma j] by rewrite inE eq_sym; exact: hs.
    by rewrite (itsr_fraction_copy_on _ _ _ _ hx hjn) cards1 expr1.
  + exact: itsr_fractionT.
- by rewrite -big_mkcond prodr_const.
Qed.

Lemma itsr_fraction_constant_section (X Y : finType) (P : pred X)
    (Q : X -> pred Y) (c : R) :
  (forall x, itsr_fraction Y (Q x) = c) ->
  itsr_fraction [the finType of (X * Y)%type] (fun z => P z.1 && Q z.1 z.2) =
  itsr_fraction X P * c.
Proof.
move=> hq.
rewrite (itsr_fraction_product_general X Y (fun x y => P x && Q x y)).
transitivity ((\sum_(x : X) if P x then c else 0) / (#|X|)%:R).
- congr (_ / _); apply: eq_bigr => x _.
  case hp : (P x); first exact: hq.
  by rewrite /itsr_fraction card0 mul0r.
- by rewrite -big_mkcond sumr_const -mulr_natl /itsr_fraction mulrAC.
Qed.

Definition itsr_direct_fields q (a : 'I_q) (B : {set 'I_q})
    (W : {set 'I_10}) (sigma : 'I_10 -> 'I_q)
    (us : {ffun 'I_q -> itsr_field_space}) :=
  [forall i, (i \in B) ==> ((us i).1 == (us a).1)] &&
  [forall j, (j \in W) ==> (tnth (us (sigma j)).2 j == tnth (us a).2 j)].

Lemma itsr_transpose_witness q a B W sigma
    (us : {ffun 'I_q -> itsr_field_space}) :
  itsr_direct_witness _ _ _ _ a B W sigma (itsr_transpose q us) =
  itsr_direct_fields q a B W sigma us.
Proof.
rewrite /itsr_direct_witness /itsr_direct_fields /itsr_copy_on !itsr_familyE.
congr (_ && _).
- apply: eq_forallb => i.
  rewrite /itsr_transpose /= !ffunE.
  by case: (i \in B).
- apply: eq_forallb => j.
  case hj : (j \in W); last by [].
  rewrite /= itsr_familyE.
  apply/idP/idP.
  + move/forallP=> hf; have := hf (sigma j).
    by rewrite inE eqxx /itsr_transpose /= !ffunE.
  + move=> he; apply/forallP=> i.
    rewrite inE; case hi : (i == sigma j); last by [].
    by rewrite (eqP hi) /itsr_transpose /= !ffunE.
Qed.

Lemma itsr_fraction_direct_fields q (a : 'I_q) (B : {set 'I_q})
    (W : {set 'I_10}) (sigma : 'I_10 -> 'I_q) :
  a \notin B -> (forall j, j \in W -> sigma j != a) ->
  itsr_fraction [the finType of {ffun 'I_q -> itsr_field_space}]
    (itsr_direct_fields q a B W sigma) =
  shrincs_itsr_bound.inv_pow2 45 ^+ #|B| * shrincs_itsr_bound.inv_pow2 13 ^+ #|W|.
Proof.
move=> ha hs.
have hb : bijective (itsr_transpose q).
{ exists (itsr_untranspose q); [exact: itsr_transposeK | exact: itsr_untransposeK]. }
have he := itsr_fraction_bij _ _ _ hb (itsr_direct_witness _ _ _ _ a B W sigma).
have hh : (0 < #|itsr_instance_space|)%nat by rewrite itsr_instance_card expn_gt0.
have hx : (0 < #|[the finType of 'I_8192]|)%nat by rewrite card_ord.
rewrite (itsr_fraction_direct_witness _ _ _ _ _ _ _ _ hh hx ha hs) in he.
rewrite itsr_instance_card card_ord in he.
rewrite -he.
apply: itsr_fraction_eq => us.
exact: esym (itsr_transpose_witness q a B W sigma us).
Qed.

Definition itsr_field_witness q p (a : 'I_q) (B : {set 'I_q})
    (W : {set 'I_10}) (sigma : 'I_10 -> 'I_q)
    (z : {ffun 'I_q -> itsr_field_space} * {ffun 'I_p -> itsr_field_space}) :=
  itsr_direct_fields q a B W sigma z.1 &&
  itsr_fields_covered p (~: W) (z.1 a) z.2.

Lemma itsr_fraction_field_witness q p (a : 'I_q) (B : {set 'I_q})
    (W : {set 'I_10}) (sigma : 'I_10 -> 'I_q) :
  a \notin B -> (forall j, j \in W -> sigma j != a) ->
  itsr_fraction [the finType of
    ({ffun 'I_q -> itsr_field_space} * {ffun 'I_p -> itsr_field_space})%type]
    (itsr_field_witness q p a B W sigma) =
  shrincs_itsr_bound.inv_pow2 45 ^+ #|B| * shrincs_itsr_bound.inv_pow2 13 ^+ #|W| *
  shrincs_itsr_bound.Gamma (10 - #|W|) p.
Proof.
move=> ha hs.
rewrite /itsr_field_witness.
rewrite (itsr_fraction_constant_section _ _ (itsr_direct_fields q a B W sigma)
  (fun us : {ffun 'I_q -> itsr_field_space} => itsr_fields_covered p (~: W) (us a))
  (shrincs_itsr_bound.Gamma (10 - #|W|) p)).
- move=> us; by rewrite itsr_Gamma_fields cardsCs card_ord setCK.
- by rewrite (itsr_fraction_direct_fields q a B W sigma ha hs).
Qed.

Lemma itsr_product_image_uniform (X Y U V : finType) (f : X -> U) (g : Y -> V) :
  dmargin f (drat (enum X) : {distr X / R}) = (drat (enum U) : {distr U / R}) ->
  dmargin g (drat (enum Y) : {distr Y / R}) = (drat (enum V) : {distr V / R}) ->
  dmargin (fun z : X * Y => (f z.1, g z.2))
    (drat (enum [the finType of (X * Y)%type]) : {distr (X * Y)%type / R}) =
    (drat (enum [the finType of (U * V)%type]) : {distr (U * V)%type / R}).
Proof.
move=> hf hg; apply: distr_ext => -[u v].
rewrite uniform_image_point.
change (itsr_fraction [the finType of (X * Y)%type]
  (fun z => (f z.1, g z.2) == (u,v)) =
  (drat (enum [the finType of (U * V)%type]) : {distr (U * V)%type / R}) (u,v)).
have he : (fun z : X * Y => (f z.1,g z.2) == (u,v)) =1
    (fun z => (f z.1 == u) && (g z.2 == v)) by move=> [x y]; by [].
rewrite (itsr_fraction_eq _ _ _ he)
  (itsr_fraction_product X Y (fun x => f x == u) (fun y => g y == v)).
rewrite /itsr_fraction -(@uniform_image_point X U f u)
  -(@uniform_image_point Y V g v).
by rewrite hf hg !uniform_finite_point card_prod natrM invfM.
Qed.

Lemma itsr_full_witness_probability q p (a : 'I_q) (B : {set 'I_q})
    (W : {set 'I_10}) (sigma : 'I_10 -> 'I_q) :
  a \notin B -> (forall j, j \in W -> sigma j != a) ->
  dmargin (fun z : {ffun 'I_q -> 32.-tuple byte_fin} *
      {ffun 'I_p -> 32.-tuple byte_fin} =>
    itsr_field_witness q p a B W sigma
      (itsr_full_fields q z.1, itsr_full_fields p z.2))
    (drat (enum [the finType of ({ffun 'I_q -> 32.-tuple byte_fin} *
      {ffun 'I_p -> 32.-tuple byte_fin})%type]) :
      {distr ({ffun 'I_q -> 32.-tuple byte_fin} *
        {ffun 'I_p -> 32.-tuple byte_fin})%type / R}) true =
  shrincs_itsr_bound.inv_pow2 45 ^+ #|B| * shrincs_itsr_bound.inv_pow2 13 ^+ #|W| *
  shrincs_itsr_bound.Gamma (10 - #|W|) p.
Proof.
move=> ha hs.
rewrite -(itsr_margin_comp _ _ _
  (fun z : {ffun 'I_q -> 32.-tuple byte_fin} *
      {ffun 'I_p -> 32.-tuple byte_fin} =>
    (itsr_full_fields q z.1, itsr_full_fields p z.2))
  (itsr_field_witness q p a B W sigma)).
rewrite (itsr_product_image_uniform _ _ _ _ _ _
  (itsr_full_fields_uniform q) (itsr_full_fields_uniform p)).
rewrite itsr_fraction_probability.
exact: itsr_fraction_field_witness.
Qed.
