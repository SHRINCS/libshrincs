(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_finite_witness

    Finite witnesses for coverage by challenge digests and pulled direct
    digests. Missing positions select a nonempty image, with an onto
    assignment from those positions to the selected direct digests. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.rom Require Import
  itsr_fibre itsr_coverage_probability itsr_witness_probability itsr_witness_count.

#[local] Open Scope set_scope.

Definition itsr_field_match (u v : itsr_field_space) (j : 'I_10) :=
  (v.1 == u.1) && (tnth v.2 j == tnth u.2 j).

Definition itsr_extend q (a : 'I_q) (B : {set 'I_q}) (W : {set 'I_10})
    (s : {ffun itsr_set_type [the finType of 'I_10] W ->
      itsr_set_type [the finType of 'I_q] B}) (j : 'I_10) : 'I_q :=
  if insub j is Some x then sval (s x) else a.

Lemma itsr_extendE q (a : 'I_q) B W s
    (j : itsr_set_type [the finType of 'I_10] W) :
  itsr_extend q a B W s (sval j) = sval (s j).
Proof.
rewrite /itsr_extend insubT.
- move=> hj; congr (sval (s _)); exact: val_inj.
- exact: valP.
Qed.

Lemma itsr_extend_ne q (a : 'I_q) (B : {set 'I_q}) (W : {set 'I_10}) s :
  a \notin B -> forall j, j \in W -> itsr_extend q a B W s j != a.
Proof.
move=> ha j hj.
have he := itsr_extendE q a B W s (Sub j hj).
rewrite he; apply/negP=>/eqP heq.
have hmem := valP (s (Sub j hj)).
change (is_true (sval (s (Sub j hj)) \in B)) in hmem.
by rewrite heq (negbTE ha) in hmem.
Qed.

Lemma itsr_finite_witness q p (us : {ffun 'I_q -> itsr_field_space})
    (vs : {ffun 'I_p -> itsr_field_space}) (P : {set 'I_q}) (a : 'I_q) :
  a \notin P ->
  (forall j, ([exists i, itsr_field_match (us a) (vs i) j] ||
    [exists i, (i \in P) && itsr_field_match (us a) (us i) j])%bool) ->
  itsr_fields_covered p setT (us a) vs \/
  exists B W (s : {ffun itsr_set_type [the finType of 'I_10] W ->
    itsr_set_type [the finType of 'I_q] B}),
  [/\ (0 < #|B|)%nat, B \subset P, (#|B| <= #|W|)%nat &
    itsr_surjective _ _ s] /\
  itsr_field_witness q p a B W (itsr_extend q a B W s) (us,vs).
Proof.
move=> ha hc.
case he: (itsr_fields_covered p setT (us a) vs); first by left.
right.
set W := [set j : 'I_10 | ~~ [exists i, itsr_field_match (us a) (vs i) j]].
have hm j : j \in W -> exists i, (i \in P) && itsr_field_match (us a) (us i) j.
{ rewrite inE => hj; have /orP [hv|/existsP hv] := hc j; last exact hv.
  by rewrite hv in hj. }
pose choose j := odflt a
  (pick (fun i => (i \in P) && itsr_field_match (us a) (us i) j)).
have hchoose j : j \in W ->
    (choose j \in P) && itsr_field_match (us a) (us (choose j)) j.
{ move=> hj; rewrite /choose; case: pickP => [i hi|hn]; first exact hi.
  have [i hi] := hm j hj; by have := hn i; rewrite hi. }
set B := choose @: W.
have hB j : j \in W -> choose j \in B by move=> hj; apply/imsetP; exists j.
have hsub : B \subset P.
{ apply/subsetP=>i /imsetP [j hj ->]; exact: (andP (hchoose j hj)).1. }
have hw : W != set0.
{ apply/negP=>/eqP hw; have hh : itsr_fields_covered p setT (us a) vs.
  { apply/forallP=>j; rewrite inE /=.
    have hz : j \notin W by rewrite hw inE.
    by move: hz; rewrite inE negbK. }
  by rewrite he in hh. }
have hb : (0 < #|B|)%nat.
{ have /set0Pn [j hj] := hw; apply/card_gt0P; exists (choose j); exact: hB. }
pose s : {ffun itsr_set_type [the finType of 'I_10] W ->
    itsr_set_type [the finType of 'I_q] B} :=
  [ffun j => Sub (choose (sval j)) (hB (sval j) (valP j))].
have hs : itsr_surjective _ _ s.
{ apply/forallP=>i; have /imsetP [j hj heq] := valP i.
  apply/existsP; exists (Sub j hj : itsr_set_type [the finType of 'I_10] W).
  apply/eqP/val_inj; rewrite /s ffunE /=; exact: esym heq. }
exists B, W, s; split.
- constructor=>//; exact: leq_imset_card.
- apply/andP; split.
  + apply/andP; split.
    * apply/forallP=>i; apply/implyP=>/imsetP [j hj ->].
      exact: (andP (andP (hchoose j hj)).2).1.
    * apply/forallP=>j; apply/implyP=>hj.
      have hext := itsr_extendE q a B W s (Sub j hj).
      rewrite hext /s ffunE /=.
      exact: (andP (andP (hchoose j hj)).2).2.
  + apply/forallP=>j; rewrite inE; apply/implyP=>hj.
    by move: hj; rewrite inE negbK.
Qed.
