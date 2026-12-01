(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_surjections

    Exact counting of the surjections used by missing-coordinate witnesses. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.rom Require Import itsr_numeric itsr_occupancy.

Import itsr_numeric.

Definition itsr_tuple_onto (X : finType) n (t : n.-tuple X) :=
  [forall x : X, x \in t].
Definition itsr_onto_count (X : finType) n :=
  #|[pred t : n.-tuple X | itsr_tuple_onto X n t]|.

Lemma itsr_cons_tuple_bij (X : finType) n :
  bijective (fun xt : X * n.-tuple X => [tuple of xt.1 :: xt.2]).
Proof.
exists (fun t : n.+1.-tuple X => (thead t, [tuple of behead t])).
- move=> [x t]; congr (_, _); apply: val_inj; by [].
- move=> t; exact: esym (tuple_eta t).
Qed.

Lemma itsr_card_bij (X Y : finType) (f : X -> Y) : bijective f ->
  forall P : pred Y, #|[pred x | P (f x)]| = #|P|.
Proof.
move=> hb P.
have hi : injective f by case: hb => g hg _; exact: can_inj hg.
have ho : forall y, y \in codom f.
{ case: hb => g hg hf y; apply/codomP; exists (g y); exact: esym (hf y). }
rewrite (card_preim hi P).
apply: eq_card => y.
by rewrite !inE ho.
Qed.

Lemma itsr_card_product_sum (X Y : finType) (P : pred (X * Y)) :
  #|P| = (\sum_(x : X) #|[pred y | P (x, y)]|)%nat.
Proof.
under eq_bigr do rewrite -sum1_card big_mkcond.
rewrite pair_bigA -(sum1_card P) big_mkcond.
by apply: eq_bigr => -[x y] _.
Qed.

Lemma itsr_onto_cons (X : finType) n x (t : n.-tuple X) :
  itsr_tuple_onto X n.+1 [tuple of x :: t] && (x \in t) =
  itsr_tuple_onto X n t.
Proof.
apply/idP/idP.
- move/andP=> [/forallP hc hx]; apply/forallP=> y.
  have := hc y.
  rewrite inE; case/orP=> [/eqP -> | hy] //.
- move/forallP=> hc; apply/andP; split.
  + apply/forallP=> y; by rewrite inE hc orbT.
  + exact: hc.
Qed.

Definition itsr_without (X : finType) (x : X) :=
  [the finType of {y : X | y != x}].
Definition itsr_embed_tuple (X : finType) (x : X) n
    (t : n.-tuple (itsr_without X x)) : n.-tuple X :=
  [tuple of [seq sval y | y <- t]].

Lemma itsr_embed_tuple_inj (X : finType) (x : X) n :
  injective (itsr_embed_tuple X x n).
Proof.
move=> a b he; apply: eq_from_tnth => i; apply: val_inj.
have ht := congr1 (fun t => tnth t i) he.
by move: ht; rewrite /itsr_embed_tuple !tnth_map.
Qed.

Lemma itsr_embed_tuple_missing (X : finType) (x : X) n t :
  x \notin itsr_embed_tuple X x n t.
Proof.
rewrite /itsr_embed_tuple /=.
apply/negP=> /mapP [y hy he].
have hn := valP y.
change (is_true (sval y != x)) in hn.
by rewrite -he eqxx in hn.
Qed.

Lemma itsr_embed_tuple_onto (X : finType) (x : X) n t :
  itsr_tuple_onto X n.+1 [tuple of x :: itsr_embed_tuple X x n t] =
  itsr_tuple_onto (itsr_without X x) n t.
Proof.
apply/idP/idP.
- move/forallP=> hc; apply/forallP=> y.
  have := hc (sval y).
  rewrite inE /itsr_embed_tuple /=.
  case/orP=> [he | /mapP [z hz he]].
  + have hn := valP y; change (is_true (sval y != x)) in hn.
    by rewrite (eqP he) eqxx in hn.
  + have he' : y = z by apply: val_inj; exact he.
    by rewrite he'.
- move/forallP=> hc; apply/forallP=> y.
  rewrite inE.
  case hy : (y == x); first by [].
  apply/orP; right.
  have hn : y != x by rewrite hy.
  pose z : itsr_without X x := exist _ y hn.
  rewrite /itsr_embed_tuple /=.
  apply/mapP; exists z; first exact: hc.
  by [].
Qed.

Lemma itsr_embed_tuple_exists (X : finType) (x : X) n (t : n.-tuple X) :
  x \notin t -> exists u : n.-tuple (itsr_without X x),
    itsr_embed_tuple X x n u = t.
Proof.
move=> hx.
have hn (i : 'I_n) : tnth t i != x.
{ apply/eqP=> he; have hi := mem_tnth i t; by rewrite he (negbTE hx) in hi. }
pose u : n.-tuple (itsr_without X x) :=
  [tuple exist _ (tnth t i) (hn i) | i < n].
exists u; apply: eq_from_tnth => i.
by rewrite /itsr_embed_tuple tnth_map /u tnth_mktuple.
Qed.

Lemma itsr_onto_missing_count (X : finType) n x :
  #|[pred t : n.-tuple X |
    itsr_tuple_onto X n.+1 [tuple of x :: t] && (x \notin t)]| =
  itsr_onto_count (itsr_without X x) n.
Proof.
rewrite /itsr_onto_count -(card_image (itsr_embed_tuple_inj X x n)).
apply: eq_card => t.
apply/idP/imageP.
- move/andP=> [hc hx].
  have [u he] := itsr_embed_tuple_exists X x n t hx.
  exists u; last exact: esym he.
  rewrite inE -itsr_embed_tuple_onto he.
  exact hc.
- move=> [u hu ->].
  rewrite inE itsr_embed_tuple_missing andbT itsr_embed_tuple_onto.
  exact hu.
Qed.

Lemma itsr_onto_step (X : finType) n :
  itsr_onto_count X n.+1 =
  (\sum_(x : X) (itsr_onto_count X n +
    itsr_onto_count (itsr_without X x) n))%nat.
Proof.
rewrite {1}/itsr_onto_count.
rewrite -(itsr_card_bij _ _ _ (itsr_cons_tuple_bij X n)) itsr_card_product_sum.
apply: eq_bigr => x _.
rewrite -(cardID (fun t : n.-tuple X => x \in t)).
congr (_ + _)%nat.
- rewrite /itsr_onto_count; apply: eq_card => t.
  by rewrite !inE itsr_onto_cons.
- rewrite -itsr_onto_missing_count; apply: eq_card => t.
  by rewrite !inE andbC.
Qed.

Lemma itsr_without_card (X : finType) (x : X) :
  #|itsr_without X x| = (#|X|).-1.
Proof. by rewrite /itsr_without card_sub cardC1. Qed.

Lemma itsr_onto_nil (X : finType) (t : 0.-tuple X) :
  itsr_tuple_onto X 0 t = (#|X| == 0%nat).
Proof.
rewrite /itsr_tuple_onto (tuple0 t).
apply/idP/idP.
- move/forallP=> hc; apply/eqP/eq_card0=> x.
  have := hc x; by [].
- move/eqP=> hc; apply/forallP=> x.
  have hp : (0 < #|X|)%nat by apply/card_gt0P; exists x.
  by rewrite hc in hp.
Qed.

Lemma itsr_onto_empty (X : finType) n :
  #|X| = 0%nat -> itsr_onto_count X n.+1 = 0%nat.
Proof.
move=> he; rewrite itsr_onto_step big1 // => x _.
have hp : (0 < #|X|)%nat by apply/card_gt0P; exists x.
by rewrite he in hp.
Qed.

Lemma itsr_onto_count_formula n (X : finType) :
  itsr_onto_count X n = (factorial (#|X|) * stirling2 n (#|X|))%nat.
Proof.
elim: n X => [X | n IH X].
- rewrite /itsr_onto_count.
  have he : [pred t : 0.-tuple X | itsr_tuple_onto X 0 t] =1
      (fun _ => #|X| == 0%nat) by move=> t; exact: itsr_onto_nil.
  rewrite (eq_card he).
  case hc : #|X| => [|m].
  + by rewrite eqxx card_tuple expn0.
  + rewrite /= muln0; exact: card0.
- case hc : #|X| => [|m].
  + rewrite itsr_onto_empty //.
  + rewrite itsr_onto_step.
    under eq_bigr => x _ do rewrite !IH itsr_without_card hc.
    rewrite sum_nat_const hc.
    change ((m.+1 * ((m.+1)`! * stirling2 n m.+1 +
      m`! * stirling2 n m))%nat =
      ((m.+1)`! * (m.+1 * stirling2 n m.+1 + stirling2 n m))%nat).
    rewrite !mulnDr.
    congr (_ + _)%nat.
    * rewrite -mulnDr.
      change ((m.+1 * ((m.+1)`! * stirling2 n m.+1))%nat =
        ((m.+1)`! * (m.+1 * stirling2 n m.+1))%nat).
      exact: mulnCA.
    * by rewrite factS mulnA.
Qed.

Lemma itsr_surjection_count (I X : finType) :
  #|[pred f : {ffun I -> X} | [forall x : X, [exists i : I, f i == x]]]| =
  (factorial (#|X|) * stirling2 (#|I|) (#|X|))%nat.
Proof.
have hb : bijective (@fgraph I X).
{ exists (@Finfun I X); [exact: fgraphK | exact: FinfunK]. }
rewrite -itsr_onto_count_formula /itsr_onto_count -(itsr_card_bij _ _ _ hb).
apply: eq_card => f.
rewrite /itsr_tuple_onto.
apply: eq_forallb => x.
apply/existsP/codomP.
- move=> [i /eqP he]; exists i; exact: esym he.
- move=> [i he]; exists i; exact/eqP/esym.
Qed.
