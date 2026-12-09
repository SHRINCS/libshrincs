(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_post

    After revelation targets are frozen. Every new paid entry either
    misses its decoded target or sets bad before the next operation. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind_shadow grind_state smtcr_shadow smtcr_state smtcr_invariant.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state.
#[local] Open Scope package_scope.

Section Post.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).

Lemma state_inv_post_table h x y : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = true -> getm (get_heap h (map_loc T)) x = None ->
  (~~ bad T h -> collision T Mb decode (get_heap h (tcr_pp_loc T))
    (get_heap h (targets_loc T Mb)) x y = false) ->
  state_inv T Mb C anchor enc decode
    (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)).
Proof.
move=> [hown htgt hrec hrow hco hpre hphase hseed hclean] hr hx hn.
constructor; tcr_heap; rewrite ?hr.
- exact: hown.
- exact: htgt.
- exact: hrec.
- exact: hrow.
- move=> j t m i z ht hy pp hp.
  have hz := hco j t m i z ht hy.
  rewrite hr in hz.
  have hz' := hz pp hp.
  rewrite setmE.
  case: eqP => [he|_]; last exact: hz'.
  by move: hx; rewrite -he hz'.
- by [].
- move=> _; exact: hphase hr.
- move=> _; exact: hseed hr.
- move=> _ hb x' y'.
  rewrite bad_put // in hb.
  rewrite setmE.
  case: eqP => [-> [<-]|_ hy']; first exact: hn hb.
  exact: hclean hr hb x' y' hy'.
Qed.

Definition mark_heap h x y :=
  set_heap h hit_loc
    (get_heap h hit_loc || collision T Mb decode (get_heap h (tcr_pp_loc T))
      (get_heap h (targets_loc T Mb)) x y)%bool.

Lemma state_inv_mark h x y : state_inv T Mb C anchor enc decode h ->
  state_inv T Mb C anchor enc decode (mark_heap h x y).
Proof.
move=> hi.
apply: state_inv_hit hi.
by move=> hb; rewrite hb.
Qed.

Lemma mark_store_commute h x y tab :
  mark_heap (set_heap h (map_loc T) tab) x y =
  set_heap (mark_heap h x y) (map_loc T) tab.
Proof.
rewrite /mark_heap !get_set_heap_neq //.
exact: set_heap_commut.
Qed.

Lemma state_inv_store_mark h x y : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = true -> getm (get_heap h (map_loc T)) x = None ->
  state_inv T Mb C anchor enc decode
    (mark_heap (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y).
Proof.
move=> hi hr hx.
rewrite mark_store_commute.
have hm := state_inv_mark h x y hi.
have he : get_heap (mark_heap h x y) (map_loc T) = get_heap h (map_loc T).
{ by rewrite /mark_heap get_set_heap_neq. }
rewrite -he.
apply: state_inv_post_table => //.
- by rewrite /mark_heap get_set_heap_neq.
- by rewrite he.
- move=> hb.
  rewrite /mark_heap !get_set_heap_neq //.
  apply/negbTE.
  move: hb; rewrite /bad /mark_heap; tcr_heap.
  by move/norP => [/norP [_ hc] _].
Qed.

Lemma recorded_output h j t m i : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = true ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m, i)) ->
  exists y, getm (get_heap h (targets_loc T Mb)) (anchor t) = Some (m, y) /\
    forall pp, get_heap h (tcr_pp_loc T) = Some pp ->
      getm (get_heap h (map_loc T)) ((pp, (enc t m i).1), (enc t m i).2) = Some y.
Proof.
move=> hi hr ht.
have [_ [_ [y hy]]] := record_target T Mb C anchor enc decode h hi j t m i ht.
exists y; split => //.
by move: (target_coherent T Mb C anchor enc decode h hi j t m i y ht hy); rewrite hr.
Qed.

Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, m)).

Lemma recorded_check_false h pp j t m0 i0 m i y y0 :
  state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = true -> get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m i).1 -> m != m0 ->
  getm (get_heap h (map_loc T)) ((pp, (enc t m i).1), (enc t m i).2) = Some y ->
  getm (get_heap h (map_loc T)) ((pp, (enc t m0 i0).1), (enc t m0 i0).2) = Some y0 ->
  ~~ bad T h -> (y == y0) = false.
Proof.
move=> hi hr hp ht hc hm hy hy0 hb.
have [z [hz hco]] := recorded_output h j t m0 i0 hi hr ht.
have he : z = y0 by move: (hco pp hp); rewrite hy0 => -[->].
subst z.
have [hc0 _] := record_target T Mb C anchor enc decode h hi j t m0 i0 ht.
have hd := decode_enc t m i hc0 hc.
have hn := table_clean T Mb C anchor enc decode h hi hr hb
  ((pp, (enc t m i).1), (enc t m i).2) y hy.
rewrite /collision hp /= -surjective_pairing hd hz eqxx hm /= in hn.
exact: hn.
Qed.

End Post.
