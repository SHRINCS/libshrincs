(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_occupancy

    Exact coverage probabilities for independent instance and coordinate
    tables. Conditioning on the set of challenges in the candidate instance
    yields independent coordinate occupancy; summing its size gives Gamma. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.open_pre.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Definition itsr_fraction (X : finType) (P : pred X) : R := #|P|%:R / #|X|%:R.

Lemma itsr_fraction_family (I X : finType) (P : I -> pred X) :
  itsr_fraction [the finType of {ffun I -> X}] (fun f => f \in family P) =
  \prod_(i : I) itsr_fraction X (P i).
Proof.
rewrite /itsr_fraction card_family foldrE big_map big_enum card_ffun natrX.
by rewrite natr_prod prodf_div prodr_const.
Qed.

Lemma itsr_fraction_probability (X : finType) (P : pred X) :
  dmargin P (drat (enum X) : {distr X / R}) true = itsr_fraction X P.
Proof.
rewrite uniform_image_point /fiber_size /itsr_fraction.
congr (_ / _).
apply: congr1.
apply: eq_card => x.
by rewrite !inE eqb_id.
Qed.

Lemma itsr_fractionT (X : finType) :
  (0 < #|X|)%nat -> itsr_fraction X predT = 1.
Proof.
move=> hp; rewrite /itsr_fraction divff // pnatr_eq0 -lt0n; exact hp.
Qed.

Lemma itsr_fractionC (X : finType) (P : pred X) : (0 < #|X|)%nat ->
  itsr_fraction X (predC P) = 1 - itsr_fraction X P.
Proof.
move=> hp.
have hn : (#|X|%:R : R) != 0 by rewrite pnatr_eq0 -lt0n.
have hc : (#|predC P|%:R : R) = #|X|%:R - #|P|%:R.
{ apply/eqP; by rewrite eq_sym subr_eq addrC -natrD cardC eqxx. }
by rewrite /itsr_fraction hc mulrBl divff.
Qed.

Lemma itsr_fraction1 (X : finType) (x : X) :
  itsr_fraction X (pred1 x) = #|X|%:R^-1.
Proof. by rewrite /itsr_fraction card1 div1r. Qed.

Lemma itsr_fraction_none (I X : finType) (S : {set I}) (x : X) :
  itsr_fraction [the finType of {ffun I -> X}]
    (fun f => f \in family (fun i => if i \in S then predC1 x else predT)) =
  (1 - #|X|%:R^-1) ^+ #|S|.
Proof.
rewrite itsr_fraction_family.
have hx : (0 < #|X|)%nat by apply/card_gt0P; exists x.
transitivity (\prod_(i : I)
  (if i \in S then (1 - #|X|%:R^-1) else 1) : R).
- apply: eq_bigr => i _.
  case hi: (i \in S).
  + by rewrite itsr_fractionC // itsr_fraction1.
  + by rewrite itsr_fractionT.
- by rewrite -big_mkcond prodr_const.
Qed.

Definition itsr_hit (I X : finType) (S : {set I}) (x : X)
    (f : {ffun I -> X}) :=
  ~~ (f \in family (fun i => if i \in S then predC1 x else predT)).

Lemma itsr_fraction_hit (I X : finType) (S : {set I}) (x : X) :
  itsr_fraction [the finType of {ffun I -> X}] (itsr_hit I X S x) =
  1 - (1 - #|X|%:R^-1) ^+ #|S|.
Proof.
have hfun : (0 < #|[the finType of {ffun I -> X}]|)%nat.
{ change (0 < #|{ffun I -> X}|)%nat.
  rewrite card_ffun expn_gt0.
  apply/orP; left; apply/card_gt0P; by exists x. }
by rewrite /itsr_hit itsr_fractionC // itsr_fraction_none.
Qed.

Definition itsr_fixed_coverage (I J X : finType) (S : {set I}) (D : {set J})
    (u : J -> X) (F : {ffun J -> {ffun I -> X}}) :=
  F \in family (fun j => if j \in D then itsr_hit I X S (u j) else predT).

Lemma itsr_fraction_fixed_coverage (I J X : finType) (S : {set I})
    (D : {set J}) (u : J -> X) : (0 < #|X|)%nat ->
  itsr_fraction [the finType of {ffun J -> {ffun I -> X}}]
    (itsr_fixed_coverage I J X S D u) =
  (1 - (1 - #|X|%:R^-1) ^+ #|S|) ^+ #|D|.
Proof.
move=> hx.
have hfun : (0 < #|[the finType of {ffun I -> X}]|)%nat.
{ change (0 < #|{ffun I -> X}|)%nat.
  by rewrite card_ffun expn_gt0 hx. }
rewrite /itsr_fixed_coverage itsr_fraction_family.
transitivity (\prod_(j : J) (if j \in D then
  (1 - (1 - #|X|%:R^-1) ^+ #|S|) else 1) : R).
- apply: eq_bigr => j _.
  case hj: (j \in D).
  + exact: itsr_fraction_hit.
  + by rewrite itsr_fractionT.
- by rewrite -big_mkcond prodr_const.
Qed.

Lemma itsr_familyE (I X : finType) (P : I -> pred X) (f : {ffun I -> X}) :
  (f \in family P) = [forall i, P i (f i)].
Proof.
apply/idP/idP.
- move/familyP=> hf; apply/forallP=> i; exact: hf.
- move/forallP=> hf; apply/familyP=> i; exact: hf.
Qed.

Lemma itsr_hitE (I X : finType) (S : {set I}) (x : X) (f : {ffun I -> X}) :
  itsr_hit I X S x f = [exists i, (i \in S) && (f i == x)].
Proof.
rewrite /itsr_hit itsr_familyE negb_forall.
apply: eq_existsb => i.
by case: (i \in S); rewrite !inE /= ?negbK.
Qed.

Lemma itsr_product_if (I : finType) (S : {set I}) (a b : R) :
  (\prod_(i : I) if i \in S then a else b) =
    a ^+ #|S| * b ^+ (#|I| - #|S|).
Proof.
rewrite (bigID (fun i => i \in S)) /=.
have hs : (\prod_(i in S) if i \in S then a else b) = a ^+ #|S|.
{ rewrite (eq_bigr (fun _ => a)); first by move=> i hi; rewrite hi.
  exact: prodr_const. }
rewrite hs.
have hc : #|[predC S]| = (#|I| - #|S|)%nat by rewrite -(cardC S) addKn.
rewrite (eq_bigr (fun _ => b)); first by move=> i /negbTE hi; rewrite hi.
by rewrite prodr_const hc.
Qed.

Definition itsr_instance_class (I H : finType) (S : {set I}) (h : H)
    (f : {ffun I -> H}) :=
  f \in family (fun i => if i \in S then pred1 h else predC1 h).

Lemma itsr_fraction_instance_class (I H : finType) (S : {set I}) (h : H) :
  itsr_fraction [the finType of {ffun I -> H}] (itsr_instance_class I H S h) =
  #|H|%:R^-1 ^+ #|S| * (1 - #|H|%:R^-1) ^+ (#|I| - #|S|).
Proof.
rewrite /itsr_instance_class itsr_fraction_family.
have hh : (0 < #|H|)%nat by apply/card_gt0P; exists h.
rewrite -itsr_product_if.
apply: eq_bigr => i _.
case: (i \in S).
- exact: itsr_fraction1.
- by rewrite itsr_fractionC // itsr_fraction1.
Qed.

Lemma itsr_instance_classE (I H : finType) (S : {set I}) (h : H)
    (f : {ffun I -> H}) :
  itsr_instance_class I H S h f = ([set i | f i == h] == S).
Proof.
apply/idP/idP.
- move/familyP=> hf; apply/eqP/setP=> i.
  have := hf i.
  rewrite inE.
  by case: (i \in S); rewrite !inE; case: (f i == h).
- move/eqP=> he; apply/familyP=> i.
  have hi : (f i == h) = (i \in S) by rewrite -he inE.
  by case hs: (i \in S); rewrite !inE hi hs.
Qed.

Lemma itsr_set_size_count (I : finType) g :
  #|[pred S : {set I} | #|S| == g]| = 'C(#|I|,g).
Proof.
have h := @cards_draws I setT g.
rewrite cardsT in h.
rewrite -h.
apply: eq_card => S.
by rewrite !inE subsetT.
Qed.

Definition itsr_set_size_ord (I : finType) (S : {set I}) : 'I_(#|I|).+1.
Proof. apply: (Ordinal (m := #|S|)); by rewrite ltnS max_card. Defined.

Lemma itsr_sum_sets_by_size (I : finType) (w : nat -> R) :
  (\sum_(S : {set I}) w #|S|) =
  \sum_(g < (#|I|).+1) ('C(#|I|,g))%:R * w g.
Proof.
rewrite (partition_big (itsr_set_size_ord I) predT) //=.
apply: eq_bigr => g _.
rewrite (eq_bigl (fun S : {set I} => #|S| == g));
  first by move=> S; rewrite /itsr_set_size_ord eqE /=.
rewrite (eq_bigr (fun _ => w g)); first by move=> S /eqP ->.
rewrite sumr_const -mulr_natl.
have hc := itsr_set_size_count I g.
by rewrite hc.
Qed.

Lemma itsr_fraction_partition (X Y : finType) (f : X -> Y) (P : pred X) :
  itsr_fraction X P =
  \sum_(y : Y) itsr_fraction X (fun x => (f x == y) && P x).
Proof.
rewrite /itsr_fraction -mulr_suml -natr_sum.
congr (_ / _).
apply: congr1.
rewrite -(sum1_card P) (partition_big f predT) //=.
apply: eq_bigr => y _.
rewrite sum1_card.
apply: eq_card => x.
by change (P x && (f x == y) = (f x == y) && P x); rewrite andbC.
Qed.

Lemma itsr_fraction_product (X Y : finType) (P : pred X) (Q : pred Y) :
  itsr_fraction [the finType of (X * Y)%type] (fun xy => P xy.1 && Q xy.2) =
  itsr_fraction X P * itsr_fraction Y Q.
Proof.
rewrite /itsr_fraction cardX card_prod !natrM invfM.
ring.
Qed.

Lemma itsr_fraction_eq (X : finType) (P Q : pred X) :
  P =1 Q -> itsr_fraction X P = itsr_fraction X Q.
Proof.
move=> h; rewrite /itsr_fraction; congr (_ / _); apply: congr1.
by apply: eq_card => x; exact: h.
Qed.

Definition itsr_table_space (I J H X : finType) :=
  [the finType of ({ffun I -> H} * {ffun J -> {ffun I -> X}})%type].
Definition itsr_table_covered (I J H X : finType) (D : {set J})
    (h : H) (u : J -> X) (z : itsr_table_space I J H X) :=
  itsr_fixed_coverage I J X [set i | z.1 i == h] D u z.2.

Lemma itsr_table_occupancy (I J H X : finType) (D : {set J})
    (h : H) (u : J -> X) : (0 < #|X|)%nat ->
  itsr_fraction (itsr_table_space I J H X)
    (itsr_table_covered I J H X D h u) =
  \sum_(g < (#|I|).+1)
    ('C(#|I|,g))%:R * #|H|%:R^-1 ^+ g * (1 - #|H|%:R^-1) ^+ (#|I| - g) *
    (1 - (1 - #|X|%:R^-1) ^+ g) ^+ #|D|.
Proof.
move=> hx.
rewrite (itsr_fraction_partition _ [the finType of {set I}]
  (fun z : itsr_table_space I J H X => [set i | z.1 i == h])).
transitivity (\sum_(S : {set I})
  itsr_fraction [the finType of {ffun I -> H}] (itsr_instance_class I H S h) *
  itsr_fraction [the finType of {ffun J -> {ffun I -> X}}]
    (itsr_fixed_coverage I J X S D u)).
- apply: eq_bigr => S _.
  rewrite -itsr_fraction_product.
  apply: itsr_fraction_eq => z.
  rewrite /itsr_table_covered itsr_instance_classE.
  case he: ([set i | z.1 i == h] == S); last by [].
  by rewrite (eqP he).
- under eq_bigr do
    rewrite itsr_fraction_instance_class itsr_fraction_fixed_coverage //.
  rewrite (itsr_sum_sets_by_size I (fun g =>
    #|H|%:R^-1 ^+ g * (1 - #|H|%:R^-1) ^+ (#|I| - g) *
    (1 - (1 - #|X|%:R^-1) ^+ g) ^+ #|D|)).
  apply: eq_bigr => g _.
  ring.
Qed.

Lemma itsr_fraction_bij (X Y : finType) (f : X -> Y) : bijective f ->
  forall P : pred Y, itsr_fraction X (fun x => P (f x)) = itsr_fraction Y P.
Proof.
move=> hb P.
have hi : injective f by case: hb => g hg _; exact: can_inj hg.
have ho : forall y, y \in codom f.
{ case: hb => g hg hf y.
  apply/codomP; exists (g y); exact: esym (hf y). }
rewrite /itsr_fraction (bij_eq_card hb).
congr (_ / _).
apply: congr1.
rewrite (card_preim hi P).
apply: eq_card => y.
by rewrite !inE ho.
Qed.

Lemma itsr_fraction_map_function (I X Y : finType) (f : X -> Y)
    (ys : {ffun I -> Y}) :
  itsr_fraction [the finType of {ffun I -> X}]
    (fun xs => [ffun i => f (xs i)] == ys) =
  \prod_(i : I) itsr_fraction X (fun x => f x == ys i).
Proof.
transitivity (itsr_fraction [the finType of {ffun I -> X}]
  (fun xs => xs \in family (fun i x => f x == ys i))).
- apply: itsr_fraction_eq => xs.
  apply/idP/idP.
  + move/eqP/ffunP=> hf; apply/familyP=> i; apply/eqP.
    by move: (hf i); rewrite ffunE.
  + move/familyP=> hf; apply/eqP/ffunP=> i.
    rewrite ffunE; exact: eqP (hf i).
- exact: itsr_fraction_family.
Qed.

Lemma itsr_function_image_uniform (I X Y : finType) (f : X -> Y) :
  dmargin f (drat (enum X) : {distr X / R}) =
    (drat (enum Y) : {distr Y / R}) ->
  dmargin (fun xs : {ffun I -> X} => [ffun i => f (xs i)])
    (drat (enum [the finType of {ffun I -> X}]) : {distr {ffun I -> X} / R}) =
  (drat (enum [the finType of {ffun I -> Y}]) : {distr {ffun I -> Y} / R}).
Proof.
move=> hu; apply: distr_ext => ys.
rewrite uniform_image_point.
change (itsr_fraction [the finType of {ffun I -> X}]
  (fun xs => [ffun i => f (xs i)] == ys) =
  (drat (enum [the finType of {ffun I -> Y}]) : {distr {ffun I -> Y} / R}) ys).
rewrite itsr_fraction_map_function.
have hp i : itsr_fraction X (fun x => f x == ys i) = #|Y|%:R^-1.
{ rewrite /itsr_fraction -(@uniform_image_point X Y f (ys i))
    hu uniform_finite_point.
  by []. }
under eq_bigr do rewrite hp.
by rewrite prodr_const uniform_finite_point card_ffun natrX exprVn.
Qed.
