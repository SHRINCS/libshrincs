(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.state

    A successful anchor names its entire selected input and an accepted
    output. Before revelation every other decoded entry at that anchor
    came from the rejected search prefix. After revelation [table_clean]
    covers both these free entries and paid reads on a good execution. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow smtcr_shadow smtcr_table smtcr_state smtcr_invariant.
From Shrincs.internal.ssprove.suf.grind Require Import shadow.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow strong_shadow.
#[local] Open Scope package_scope.

Section State.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)) (prp : th_N T -> bool).

Record state_inv (h : heap) : Prop := {
  target_reserved : forall a x y,
    getm (get_heap h (targets_loc T (row_input T))) a = Some (x, y) ->
    a \in get_heap h (tcr_tws_loc T);
  target_selected : forall a x y,
    getm (get_heap h (targets_loc T (row_input T))) a = Some (x, y) -> prp y;
  record_target : forall j t m i,
    getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j =
      Some (t, (m, i)) ->
    C t /\ C (enc t m i).1 /\
      exists y, getm (get_heap h (targets_loc T (row_input T))) (anchor t) =
        Some (enc t m i, y);
  row_prefix : forall x y a z,
    getm (row_table T (get_heap h (row_loc T))) x = Some y ->
    decode x = Some (a, z) ->
    a \in get_heap h (tcr_tws_loc T) /\
      forall x0 y0, getm (get_heap h (targets_loc T (row_input T))) a = Some (x0, y0) ->
        z != x0 -> ~~ prp y;
  target_coherent : forall j t m i y,
    getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m, i)) ->
    getm (get_heap h (targets_loc T (row_input T))) (anchor t) = Some (enc t m i, y) ->
    if get_heap h tcr_rev_loc then
      forall pp, get_heap h (tcr_pp_loc T) = Some pp ->
        getm (get_heap h (map_loc T)) ((pp, (enc t m i).1), (enc t m i).2) = Some y
    else getm (row_table T (get_heap h (row_loc T))) (enc t m i) = Some y;
  pre_seeds : get_heap h tcr_rev_loc = false -> forall x y,
    getm (get_heap h (map_loc T)) x = Some y ->
    x.1.1 \in get_heap h (seeds_loc T);
  phase_row : get_heap h tcr_rev_loc = true -> get_heap h (row_loc T) = [::];
  phase_seed : get_heap h tcr_rev_loc = true -> isSome (get_heap h (tcr_pp_loc T));
  table_clean : get_heap h tcr_rev_loc = true -> ~~ bad T h -> forall x y,
    getm (get_heap h (map_loc T)) x = Some y ->
    collision T (row_input T) decode (get_heap h (tcr_pp_loc T))
      (get_heap h (targets_loc T (row_input T))) x y = false
}.

Lemma state_inv_empty : state_inv empty_heap.
Proof.
constructor; rewrite ?get_empty_heap /=.
- by move=> a m y; rewrite emptymE.
- by move=> a m y; rewrite emptymE.
- by move=> j t m i; rewrite emptymE.
- by move=> x y a z; rewrite /row_table emptymE.
- by move=> j t m i y; rewrite emptymE.
- by move=> _ x y; rewrite emptymE.
- by [].
- by [].
- by [].
Qed.

Lemma target_fresh h a : state_inv h ->
  a \notin get_heap h (tcr_tws_loc T) ->
  getm (get_heap h (targets_loc T (row_input T))) a = None.
Proof.
move=> hi ha.
case he: (getm (get_heap h (targets_loc T (row_input T))) a) => [[m y]|] //.
have hs := target_reserved h hi a m y he.
by move: ha; rewrite hs.
Qed.

Lemma pre_unseen h pp x : state_inv h ->
  get_heap h tcr_rev_loc = false -> pp \notin get_heap h (seeds_loc T) ->
  getm (get_heap h (map_loc T)) ((pp, x.1), x.2) = None.
Proof.
move=> hi hr hp.
case he: (getm (get_heap h (map_loc T)) ((pp, x.1), x.2)) => [y|] //.
have hs := pre_seeds h hi hr ((pp, x.1), x.2) y he.
by move: hp; rewrite hs.
Qed.

Lemma state_inv_put h (l : Location) (v : l) :
  (forall l' : Location, fhas (strong_shadow.locations T Mb) l' -> l'.1 != l.1) ->
  state_inv h -> state_inv (set_heap h l v).
Proof.
move=> hn [hres hsel hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad !get_set_heap_neq; eauto.
all: apply: hn; rewrite /strong_shadow.locations; fmap_solve.
Qed.

Lemma state_inv_count h n : state_inv h -> state_inv (set_heap h count_loc n).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad !get_set_heap_neq //; eauto.
Qed.

Lemma state_inv_hit h (b : bool) : (get_heap h hit_loc -> b) ->
  state_inv h -> state_inv (set_heap h hit_loc b).
Proof.
move=> hm [hres hsel hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite !get_set_heap_neq //; eauto.
move=> hr hb x y hx.
apply: hclean hr _ x y hx.
apply/negP => ho.
move/negP: hb; apply.
exact: bad_hit_mono hm ho.
Qed.

Lemma state_inv_pre_seeds h ss : state_inv h ->
  get_heap h tcr_rev_loc = false ->
  {subset get_heap h (seeds_loc T) <= ss} ->
  state_inv (set_heap h (seeds_loc T) ss).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean] hr hss.
rewrite hr in hco hpre hphase hseed hclean.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // ?hr; eauto.
Qed.

Lemma state_inv_pre_table h x y : state_inv h ->
  get_heap h tcr_rev_loc = false -> x.1.1 \in get_heap h (seeds_loc T) ->
  state_inv (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean] hr hx.
rewrite hr in hco hpre hphase hseed hclean.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // ?hr; eauto.
move=> _ x' y'; rewrite setmE.
case: eqP => [-> _|_ hy']; first exact: hx.
exact: hpre erefl x' y' hy'.
Qed.

Lemma state_inv_pre_seed h pp : state_inv h ->
  get_heap h tcr_rev_loc = false -> state_inv (set_heap h (tcr_pp_loc T) (Some pp)).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean] hr.
rewrite hr in hco hpre hphase hseed hclean.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // ?hr; eauto.
Qed.

End State.
