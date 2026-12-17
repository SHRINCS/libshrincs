(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.post

    At revelation the rejected prefix misses the selected output. The
    splice therefore creates no collision. After revelation every paid
    read uses the original marker on full inputs and keeps the selected
    value cached. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind_shadow grind_post grind_semantics
  smtcr_shadow smtcr_state smtcr_invariant smtcr_check
  completion completed_invariant.
From Shrincs.internal.ssprove.rom Require Import smtcr_table.
From Shrincs.internal.ssprove.suf.grind Require Import shadow state.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_post grind_semantics.
Import strong_shadow.
#[local] Open Scope package_scope.

Section Reveal.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)) (prp : th_N T -> bool).

Lemma splice_clean h pp x y : state_inv T Mb C anchor enc decode prp h ->
  get_heap h (tcr_pp_loc T) = Some pp -> ~~ bad T h ->
  getm (splice T pp (get_heap h (row_loc T)) (get_heap h (map_loc T))) x = Some y ->
  collision T (row_input T) decode (get_heap h (tcr_pp_loc T))
    (get_heap h (targets_loc T (row_input T))) x y = false.
Proof.
move=> hi hp hb.
case hr: (get_heap h tcr_rev_loc).
- rewrite (phase_row T Mb C anchor enc decode prp h hi hr) splice_nil.
  exact: (table_clean T Mb C anchor enc decode prp h hi hr hb x y).
- case: x => [[pp' t] m].
  case: (eqVneq pp' pp) => [->|hn].
  + rewrite splice_get_row.
    case he: (getm (row_table T (get_heap h (row_loc T))) (t, m)) => [z|].
    * move=> [<-].
      rewrite /collision hp /=.
      case hd: (decode (t, m)) => [[a x0]|]; last by [].
      case ht: (getm (get_heap h (targets_loc T (row_input T))) a) => [[u y0]|];
        last by [].
      case hn: (x0 != u); last by rewrite andbF.
      have [_ hfail] := row_prefix T Mb C anchor enc decode prp h hi
        (t, m) z a x0 he hd.
      have hrej := hfail u y0 ht hn.
      have hsel := target_selected T Mb C anchor enc decode prp h hi a u y0 ht.
      have hz : z != y0 by apply/negP => /eqP heq; move: hrej; rewrite heq hsel.
      by rewrite (negbTE hz) andbF.
    * move=> hx.
      have hs := pre_seeds T Mb C anchor enc decode prp h hi hr ((pp, t), m) y hx.
      by move: hb; rewrite /bad hp hs orbT.
  + move=> _.
    rewrite /collision hp /=.
    case: (decode (t, m)) => [[a mb]|] //.
    case: (getm (get_heap h (targets_loc T (row_input T))) a) => [[mb0 y0]|] //.
    by rewrite (negbTE hn).
Qed.

Lemma state_inv_reveal h pp : state_inv T Mb C anchor enc decode prp h ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  state_inv T Mb C anchor enc decode prp (reveal_heap T h pp).
Proof.
move=> hi hp.
have hs := splice_clean h pp _ _ hi hp.
case: hi => hres hsel hrec hrow hco hpre hphase hseed hclean.
constructor; rewrite /reveal_heap; tcr_heap.
- exact: hres.
- exact: hsel.
- exact: hrec.
- by move=> x y a z; rewrite /row_table emptymE.
- move=> j t m i y ht hy pp' hp'.
  have he : pp' = pp by move: hp'; rewrite hp => -[->].
  subst pp'.
  rewrite splice_get_row.
  have hc := hco j t m i y ht hy.
  rewrite -(surjective_pairing (enc t m i)).
  case hr: (get_heap h tcr_rev_loc) in hc.
  + rewrite (hphase hr) /row_table emptymE.
    exact: hc pp hp.
  + by rewrite hc.
- by [].
- by [].
- by rewrite hp.
- move=> _ hb x y hx.
  have hb' : ~~ bad T h.
  { move: hb; rewrite /bad; tcr_heap; by []. }
  exact: hs hb' hx.
Qed.

End Reveal.

Section Post.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)) (prp : th_N T -> bool).

Lemma state_inv_post_table h x y : state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = true -> getm (get_heap h (map_loc T)) x = None ->
  (~~ bad T h -> collision T (row_input T) decode (get_heap h (tcr_pp_loc T))
    (get_heap h (targets_loc T (row_input T))) x y = false) ->
  state_inv T Mb C anchor enc decode prp
    (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean] hr hx hn.
constructor; tcr_heap; rewrite ?hr.
- exact: hres.
- exact: hsel.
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

Lemma state_inv_mark h x y : state_inv T Mb C anchor enc decode prp h ->
  state_inv T Mb C anchor enc decode prp (mark_heap T (row_input T) decode h x y).
Proof.
move=> hi.
apply: state_inv_hit hi.
by move=> hb; rewrite hb.
Qed.

Lemma state_inv_store_mark h x y : state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = true -> getm (get_heap h (map_loc T)) x = None ->
  state_inv T Mb C anchor enc decode prp
    (mark_heap T (row_input T) decode
      (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)) x y).
Proof.
move=> hi hr hx.
rewrite mark_store_commute.
have hm := state_inv_mark h x y hi.
have he : get_heap (mark_heap T (row_input T) decode h x y) (map_loc T)
    = get_heap h (map_loc T).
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

Context (hN : LosslessCode (th_dN T)).

Lemma shadow_paid_read_inv h x out : state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = true ->
  out \in dinsupp (completed_run
    (y ← read_hash T x ;; mark T (row_input T) decode x y ;; ret y) h) ->
  state_inv T Mb C anchor enc decode prp out.2.
Proof.
move=> hi hr.
rewrite shadow_paid_read_run.
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- move=> /in_dunit -> /=.
  exact: (state_inv_mark h x y hi).
- move=> /dinsupp_dlet [y hy ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: (state_inv_store_mark h x y hi hr he).
Qed.

Lemma shadow_check_tail h pp j t m0 i0 y0 x b : state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = true -> get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  getm (get_heap h (targets_loc T (row_input T))) (anchor t) = Some (enc t m0 i0, y0) ->
  completed_run
    (y ← read_hash T x ;; mark T (row_input T) decode x y ;;
      y0' ← read_hash T ((pp, (enc t m0 i0).1), (enc t m0 i0).2) ;;
      ret (if b then y == y0' else false)) h =
  \dlet_(out <- completed_run
      (y ← read_hash T x ;; mark T (row_input T) decode x y ;; ret y) h)
    dunit (match out.1 with
      | Some y => Some (if b then y == y0 else false)
      | None => None
      end, out.2).
Proof.
move=> hi hr hp ht hy.
rewrite -bind_record_ret completed_run_bind.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[y|] s] ho z' /=; last by [].
have hi' := shadow_paid_read_inv h x (Some y, s) hi hr ho.
have hf l (hm : l.1 != (map_loc T).1) (hb : l.1 != hit_loc.1) :=
  shadow_paid_read_frame T (row_input T) decode hN h x (Some y, s) l hm hb ho.
have hr' : get_heap s tcr_rev_loc = true by rewrite hf.
have hp' : get_heap s (tcr_pp_loc T) = Some pp by rewrite hf.
have ht' : getm (get_heap s (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0))
  by rewrite hf.
have hy' : getm (get_heap s (targets_loc T (row_input T))) (anchor t) = Some (enc t m0 i0, y0)
  by rewrite hf.
have hc := target_coherent T Mb C anchor enc decode prp s hi' j t m0 i0 y0 ht' hy'.
rewrite hr' in hc.
rewrite /read_hash /rom_read.
cbn [bind completed_run].
by rewrite (hc pp hp').
Qed.

End Post.
