(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_invariant

    Reserving an anchor fixes its entire base-message slice. Search reads
    preserve prior targets and may install a new target only at a fresh
    anchor. None outcomes keep the reservation and install no target. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow grind_state smud_shadow smtcr_shadow smtcr_table
  smtcr_state smtcr_invariant.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state.
#[local] Open Scope package_scope.

Section Invariant.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).

Definition reserve_heap h a m :=
  set_heap (set_heap h (tcr_tws_loc T) (rcons (get_heap h (tcr_tws_loc T)) a))
    (owners_loc T Mb) (setm (get_heap h (owners_loc T Mb)) a m).

Lemma state_inv_reserve h a m : state_inv T Mb C anchor enc decode h ->
  a \notin get_heap h (tcr_tws_loc T) ->
  state_inv T Mb C anchor enc decode (reserve_heap h a m).
Proof.
move=> hi ha.
have hf := owner_fresh T Mb C anchor enc decode h a hi ha.
case: hi => hown htgt hrec hrow hco hpre hphase hseed hclean.
constructor; rewrite /reserve_heap; tcr_heap.
- move=> a0 m0; rewrite setmE.
  case: eqP => [-> _|hn he].
  + by rewrite mem_rcons inE eqxx.
  + have hs := hown a0 m0 he.
    by rewrite mem_rcons inE hs orbT.
- move=> a0 m0 y0 ht.
  have ho := htgt a0 m0 y0 ht.
  have hn : a0 != a.
  { apply/negP => /eqP he; by move: ho; rewrite he hf. }
  by rewrite setmE (negbTE hn).
- exact: hrec.
- move=> x y hx.
  have ho := hrow x y hx.
  case hd: (decode x) => [[a0 m0]|] in ho *; last by [].
  have hn : a0 != a.
  { apply/negP => /eqP he; by move: ho; rewrite he hf. }
  by rewrite setmE (negbTE hn).
- exact: hco.
- exact: hpre.
- exact: hphase.
- exact: hseed.
- move=> hr hb x y hx.
  move: hb; rewrite /bad; tcr_heap; move=> hb.
  exact: hclean hr hb x y hx.
Qed.

Lemma state_inv_pre_row h x y : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = false ->
  getm (row_table T (get_heap h (row_loc T))) x = None ->
  (match decode x with
   | Some (a, m) => getm (get_heap h (owners_loc T Mb)) a = Some m
   | None => True
   end) ->
  state_inv T Mb C anchor enc decode
    (set_heap h (row_loc T) ((x, y) :: get_heap h (row_loc T))).
Proof.
move=> [hown htgt hrec hrow hco hpre hphase hseed hclean] hr hx hd.
constructor; tcr_heap; rewrite ?hr.
- exact: hown.
- exact: htgt.
- exact: hrec.
- move=> x0 y0.
  rewrite /row_table plant_table_cons setmE /=.
  case: eqP => [-> _|_ he]; first exact: hd.
  exact: hrow x0 y0 he.
- move=> j t m i z ht hz.
  have he := hco j t m i z ht hz.
  rewrite hr in he.
  rewrite /row_table plant_table_cons setmE /=.
  case: eqP => [heq|_]; last exact: he.
  by move: hx; rewrite -heq he.
- move=> _; exact: hpre hr.
- by [].
- by [].
- by [].
Qed.

Definition target_heap h j t m i y :=
  set_heap
    (set_heap h (stcrp_option.stcr_option_tgts_loc T Mb)
      (setm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j (t, (m, i))))
    (targets_loc T Mb) (setm (get_heap h (targets_loc T Mb)) (anchor t) (m, y)).

Lemma state_inv_target h j t m i y : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = false -> C t -> C (enc t m i).1 ->
  getm (get_heap h (owners_loc T Mb)) (anchor t) = Some m ->
  getm (get_heap h (targets_loc T Mb)) (anchor t) = None ->
  getm (row_table T (get_heap h (row_loc T))) (enc t m i) = Some y ->
  state_inv T Mb C anchor enc decode (target_heap h j t m i y).
Proof.
move=> hi hr hc hce ho hf hy.
case: hi => hown htgt hrec hrow hco hpre hphase hseed hclean.
constructor; rewrite /target_heap; tcr_heap; rewrite ?hr.
- exact: hown.
- move=> a0 m0 y0; rewrite setmE.
  case: eqP => [-> [<- _]|_ he]; first exact: ho.
  exact: htgt a0 m0 y0 he.
- move=> j0 t0 m0 i0; rewrite setmE.
  case: eqP => [_ [<- <- <-]|_ he].
  + split; first exact: hc.
    split; first exact: hce.
    exists y; by rewrite setmE eqxx.
  + have [hc0 [hce0 [y0 ht0]]] := hrec j0 t0 m0 i0 he.
    split; first exact: hc0.
    split; first exact: hce0.
    have hn : anchor t0 != anchor t.
    { apply/negP => /eqP heq; by move: ht0; rewrite heq hf. }
    exists y0; by rewrite setmE (negbTE hn).
- exact: hrow.
- move=> j0 t0 m0 i0 z; rewrite setmE.
  case: eqP => [_ [<- <- <-]|_ ht].
  + rewrite setmE eqxx => -[<-].
    exact: hy.
  + have [_ [_ [y0 ht0]]] := hrec j0 t0 m0 i0 ht.
    have hn : anchor t0 != anchor t.
    { apply/negP => /eqP heq; by move: ht0; rewrite heq hf. }
    rewrite setmE (negbTE hn) => hz.
    by move: (hco j0 t0 m0 i0 z ht hz); rewrite hr.
- move=> _; exact: hpre hr.
- by [].
- by [].
- by [].
Qed.

End Invariant.
