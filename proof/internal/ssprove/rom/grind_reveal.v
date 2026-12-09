(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_reveal

    Revealing the seed splices all searched slices into the public table.
    Slice ownership makes those free reads harmless to every recorded
    target, even though its output was selected by a predicate. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind_shadow grind_state smtcr_shadow smtcr_table smtcr_state smtcr_invariant.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state.
#[local] Open Scope package_scope.

Section Reveal.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).

Lemma splice_clean h pp x y : state_inv T Mb C anchor enc decode h ->
  get_heap h (tcr_pp_loc T) = Some pp -> ~~ bad T h ->
  getm (splice T pp (get_heap h (row_loc T)) (get_heap h (map_loc T))) x = Some y ->
  collision T Mb decode (get_heap h (tcr_pp_loc T))
    (get_heap h (targets_loc T Mb)) x y = false.
Proof.
move=> hi hp hb.
case hr: (get_heap h tcr_rev_loc).
- rewrite (phase_row T Mb C anchor enc decode h hi hr) splice_nil.
  exact: (table_clean T Mb C anchor enc decode h hi hr hb x y).
- case: x => [[pp' t] m].
  case: (eqVneq pp' pp) => [->|hn].
  + rewrite splice_get_row.
    case he: (getm (row_table T (get_heap h (row_loc T))) (t, m)) => [z|].
    * move=> [<-].
      have ho := row_owned T Mb C anchor enc decode h hi (t, m) z he.
      rewrite /collision hp /=.
      case hd: (decode (t, m)) => [[a mb]|] in ho *; last by [].
      case ht: (getm (get_heap h (targets_loc T Mb)) a) => [[mb0 y0]|]; last by [].
      have ho0 := target_owned T Mb C anchor enc decode h hi a mb0 y0 ht.
      have hm : mb = mb0 by move: ho; rewrite ho0 => -[->].
      by rewrite hm !eqxx.
    * move=> hx.
      have hs := pre_seeds T Mb C anchor enc decode h hi hr ((pp, t), m) y hx.
      by move: hb; rewrite /bad hp hs orbT.
  + move=> _.
    rewrite /collision hp /=.
    case: (decode (t, m)) => [[a mb]|] //.
    case: (getm (get_heap h (targets_loc T Mb)) a) => [[mb0 y0]|] //.
    by rewrite (negbTE hn).
Qed.

Lemma state_inv_reveal h pp : state_inv T Mb C anchor enc decode h ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  state_inv T Mb C anchor enc decode (reveal_heap T h pp).
Proof.
move=> hi hp.
have hs := splice_clean h pp _ _ hi hp.
case: hi => hown htgt hrec hrow hco hpre hphase hseed hclean.
constructor; rewrite /reveal_heap; tcr_heap.
- exact: hown.
- exact: htgt.
- exact: hrec.
- by move=> x y; rewrite /row_table emptymE.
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
