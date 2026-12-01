(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_slots

    Independently complete the unused full-output slots. A fresh slot can
    be sampled first, while already fixed outputs retain their values. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability fill_avoid fill_exchange.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Definition itsr_missing_slots (K D : choice_type) (js : seq K)
    (m : chMap K D) := [seq j <- js | j \notin domm m].

Definition itsr_complete_map (K D : choice_type) (d : dist D) (js : seq K)
    (m : chMap K D) : {distr (chMap K D) / Axioms.R} :=
  dmargin (unionm m)
    (Pr_fst (fill_code d (itsr_missing_slots K D js m) emptym)).

Lemma itsr_missing_set (K D : choice_type) (js : seq K)
    (m : chMap K D) j y :
  uniq js ->
  itsr_missing_slots K D js (setm m j y) =
  rem j (itsr_missing_slots K D js m).
Proof.
move=> hu.
rewrite /itsr_missing_slots rem_filter ?filter_uniq // -filter_predI.
apply: eq_filter => k.
by rewrite domm_set in_fset1U negb_or !inE.
Qed.

Lemma itsr_complete_peel (K D : choice_type) (d : dist D) js
    (m : chMap K D) j :
  uniq js -> j \in js -> j \notin domm m ->
  itsr_complete_map K D d js m =
  \dlet_(y <- Pr_fst d) itsr_complete_map K D d js (setm m j y).
Proof.
move=> hu hj hm.
apply: distr_ext => z.
rewrite /itsr_complete_map dmarginE.
have hu' : uniq (itsr_missing_slots K D js m) by exact: filter_uniq.
have hj' : j \in itsr_missing_slots K D js m by rewrite mem_filter hm hj.
have hn k : k \in itsr_missing_slots K D js m -> k \notin domm m.
{ by rewrite mem_filter => /andP []. }
rewrite (fill_peel_at d j _ m _ z hj' hu' hn).
apply: eq_dlet_at => y.
rewrite /itsr_complete_map (itsr_missing_set K D js m j y hu) dmarginE.
by [].
Qed.

Lemma itsr_complete_preserves (K D : choice_type) (d : dist D) js
    (m : chMap K D) x y out :
  getm m x = Some y -> out \in dinsupp (itsr_complete_map K D d js m) ->
  getm out x = Some y.
Proof.
move=> hx; rewrite /itsr_complete_map dmarginE.
move=> /dinsupp_dlet [rest hr hout].
move: hout; rewrite -in_dinsupp => /in_dunit ->.
by rewrite unionmE hx.
Qed.

Lemma itsr_fill_domain (K D : choice_type) (d : dist D) js
    (m out : chMap K D) :
  out \in dinsupp (Pr_fst (fill_code d js m)) ->
  domm out = (domm m `|` fset js)%fset.
Proof.
elim: js m => [|j js ih] m.
- rewrite fill_code_nil Pr_fst_ret => /in_dunit ->.
  by rewrite -fset0E fsetU0.
- rewrite fill_code_cons Pr_fst_bind.
  move=> /dinsupp_dlet [y hy hout].
  have he := ih (setm m j y) hout.
  rewrite he domm_set fset_cons.
  by rewrite fsetUA [j |` domm m]fsetUC -fsetUA.
Qed.

Lemma itsr_complete_domain (K D : choice_type) (d : dist D) js
    (m out : chMap K D) :
  out \in dinsupp (itsr_complete_map K D d js m) ->
  domm out = (domm m `|` fset js)%fset.
Proof.
rewrite /itsr_complete_map dmarginE.
move=> /dinsupp_dlet [rest hr hout].
move: hout; rewrite -in_dinsupp => /in_dunit ->.
rewrite domm_union (itsr_fill_domain K D d _ _ _ hr) domm0 fset0U.
apply/eq_fset => k.
rewrite !in_fsetU !in_fset /itsr_missing_slots mem_filter.
rewrite -(in_fset (unzip1 m) k).
by case: (k \in domm m).
Qed.

Lemma itsr_complete_constant (K D : choice_type) (d : dist D)
    (hd : LosslessCode d) js (m : chMap K D) {A : choiceType}
    (mu : {distr A / Axioms.R}) :
  (\dlet_(_ <- itsr_complete_map K D d js m) mu) = mu.
Proof.
rewrite /itsr_complete_map dlet_dmargin_ext.
exact: fill_const.
Qed.
