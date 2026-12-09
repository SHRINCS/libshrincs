(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_state

    Failed and successful searches own disjoint anchor/message slices.
    Returned targets remain coherent with the hidden row, then with the
    public table. On a good revealed state every cached candidate misses
    the one target determined by its decoded anchor. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow smtcr_shadow smtcr_table smtcr_state smtcr_invariant.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow.
#[local] Open Scope package_scope.

Section State.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).

Record state_inv (h : heap) : Prop := {
  owner_reserved : forall a m,
    getm (get_heap h (owners_loc T Mb)) a = Some m ->
    a \in get_heap h (tcr_tws_loc T);
  target_owned : forall a m y,
    getm (get_heap h (targets_loc T Mb)) a = Some (m, y) ->
    getm (get_heap h (owners_loc T Mb)) a = Some m;
  record_target : forall j t m i,
    getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m, i)) ->
    C t /\ C (enc t m i).1 /\
      exists y, getm (get_heap h (targets_loc T Mb)) (anchor t) = Some (m, y);
  row_owned : forall x y,
    getm (row_table T (get_heap h (row_loc T))) x = Some y ->
    match decode x with
    | Some (a, m) => getm (get_heap h (owners_loc T Mb)) a = Some m
    | None => True
    end;
  target_coherent : forall j t m i y,
    getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m, i)) ->
    getm (get_heap h (targets_loc T Mb)) (anchor t) = Some (m, y) ->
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
    collision T Mb decode (get_heap h (tcr_pp_loc T))
      (get_heap h (targets_loc T Mb)) x y = false
}.

Lemma state_inv_empty : state_inv empty_heap.
Proof.
constructor; rewrite ?get_empty_heap /=.
- by move=> a m; rewrite emptymE.
- by move=> a m y; rewrite emptymE.
- by move=> j t m i; rewrite emptymE.
- by move=> x y; rewrite /row_table emptymE.
- by move=> j t m i y; rewrite emptymE.
- by move=> _ x y; rewrite emptymE.
- by [].
- by [].
- by [].
Qed.

Lemma owner_fresh h a : state_inv h ->
  a \notin get_heap h (tcr_tws_loc T) ->
  getm (get_heap h (owners_loc T Mb)) a = None.
Proof.
move=> hi ha.
case he: (getm (get_heap h (owners_loc T Mb)) a) => [m|] //.
have hs := owner_reserved h hi a m he.
by move: ha; rewrite hs.
Qed.

Lemma target_fresh h a : state_inv h ->
  a \notin get_heap h (tcr_tws_loc T) ->
  getm (get_heap h (targets_loc T Mb)) a = None.
Proof.
move=> hi ha.
case he: (getm (get_heap h (targets_loc T Mb)) a) => [[m y]|] //.
have hs := target_owned h hi a m y he.
by move: hs; rewrite (owner_fresh h a hi ha).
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
  (forall l' : Location, fhas (grind_shadow.locations T Mb) l' -> l'.1 != l.1) ->
  state_inv h -> state_inv (set_heap h l v).
Proof.
move=> hn [hown htgt hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad !get_set_heap_neq; eauto.
all: apply: hn; rewrite /grind_shadow.locations; fmap_solve.
Qed.

Lemma state_inv_count h n : state_inv h -> state_inv (set_heap h count_loc n).
Proof.
move=> [hown htgt hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad !get_set_heap_neq //; eauto.
Qed.

Lemma state_inv_hit h (b : bool) : (get_heap h hit_loc -> b) ->
  state_inv h -> state_inv (set_heap h hit_loc b).
Proof.
move=> hm [hown htgt hrec hrow hco hpre hphase hseed hclean].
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
move=> [hown htgt hrec hrow hco hpre hphase hseed hclean] hr hss.
rewrite hr in hco hpre hphase hseed hclean.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // ?hr; eauto.
Qed.

Lemma state_inv_pre_table h x y : state_inv h ->
  get_heap h tcr_rev_loc = false -> x.1.1 \in get_heap h (seeds_loc T) ->
  state_inv (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)).
Proof.
move=> [hown htgt hrec hrow hco hpre hphase hseed hclean] hr hx.
rewrite hr in hco hpre hphase hseed hclean.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // ?hr; eauto.
move=> _ x' y'; rewrite setmE.
case: eqP => [-> _|_ hy']; first exact: hx.
exact: hpre erefl x' y' hy'.
Qed.

Lemma state_inv_pre_seed h pp : state_inv h ->
  get_heap h tcr_rev_loc = false -> state_inv (set_heap h (tcr_pp_loc T) (Some pp)).
Proof.
move=> [hown htgt hrec hrow hco hpre hphase hseed hclean] hr.
rewrite hr in hco hpre hphase hseed hclean.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // ?hr; eauto.
Qed.

End State.
