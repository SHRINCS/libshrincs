(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_invariant

    Preserve the SM-TCR target and table invariant through oracle actions. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud_shadow smtcr smtcr_shadow smtcr_table smtcr_state.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Invariant.
Context (T : thf) (C : th_T T -> bool).

Lemma target_fresh h t : state_inv T C h ->
  t \notin get_heap h (tcr_tws_loc T) -> getm (get_heap h (targets_loc T)) t = None.
Proof.
move=> hi ht.
case he: (getm (get_heap h (targets_loc T)) t) => [[m y]|] //.
have [_ ht'] := target_reserved T C h hi t m y he.
by move: ht; rewrite ht'.
Qed.

Lemma row_fresh h t m : state_inv T C h -> C t ->
  t \notin get_heap h (tcr_tws_loc T) ->
  getm (row_table T (get_heap h (row_loc T))) (t, m) = None.
Proof.
move=> hi hc ht.
case he: (getm (row_table T (get_heap h (row_loc T))) (t, m)) => [y|] //.
have [hn|hy] := row_class T C h hi t m y he.
- by move: hn; rewrite hc.
- by move: hy; rewrite (target_fresh h t hi ht).
Qed.

Lemma target_outside h t : state_inv T C h -> ~~ C t ->
  getm (get_heap h (targets_loc T)) t = None.
Proof.
move=> hi hc.
case he: (getm (get_heap h (targets_loc T)) t) => [[m y]|] //.
have [hc' _] := target_reserved T C h hi t m y he.
by move: hc; rewrite hc'.
Qed.

Lemma collision_outside h x y : state_inv T C h -> ~~ C x.1.2 ->
  collision T (get_heap h (tcr_pp_loc T)) (get_heap h (targets_loc T)) x y = false.
Proof.
move=> hi hc.
rewrite /collision (target_outside h x.1.2 hi hc).
by case: (get_heap h (tcr_pp_loc T)).
Qed.

Lemma pre_unseen h pp t m : state_inv T C h ->
  get_heap h tcr_rev_loc = false -> pp \notin get_heap h (seeds_loc T) ->
  getm (get_heap h (map_loc T)) ((pp, t), m) = None.
Proof.
move=> hi hr hp.
case he: (getm (get_heap h (map_loc T)) ((pp, t), m)) => [y|] //.
have hp' := pre_seeds T C h hi hr ((pp, t), m) y he.
by move: hp; rewrite hp'.
Qed.

Lemma state_inv_put h (l : Location) (v : l) :
  (forall l' : Location, fhas (smtcr_shadow.locations T) l' -> l'.1 != l.1) ->
  state_inv T C h -> state_inv T C (set_heap h l v).
Proof.
move=> hn [hres hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad !get_set_heap_neq; eauto.
all: apply: hn; rewrite /smtcr_shadow.locations; fmap_solve.
Qed.

Lemma state_inv_count h n : state_inv T C h ->
  state_inv T C (set_heap h count_loc n).
Proof.
move=> [hres hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad !get_set_heap_neq //; eauto.
Qed.

Lemma bad_hit_mono h (b : bool) : (get_heap h hit_loc -> b) ->
  bad T h -> bad T (set_heap h hit_loc b).
Proof.
move=> hm.
rewrite /bad get_set_heap_eq get_set_heap_neq // get_set_heap_neq //.
move/orP => [hb|hs]; apply/orP; [left; exact: hm | by right].
Qed.

Lemma state_inv_hit h (b : bool) : (get_heap h hit_loc -> b) ->
  state_inv T C h -> state_inv T C (set_heap h hit_loc b).
Proof.
move=> hm [hres hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite !get_set_heap_neq //; eauto.
move=> hr hb x y hx.
apply: hclean hr _ x y hx.
apply/negP => ho.
move/negP: hb; apply.
exact: bad_hit_mono hm ho.
Qed.

Lemma state_inv_pre_seeds h ss : state_inv T C h ->
  get_heap h tcr_rev_loc = false ->
  (forall pp, pp \in get_heap h (seeds_loc T) -> pp \in ss) ->
  state_inv T C (set_heap h (seeds_loc T) ss).
Proof.
move=> [hres hrec hrow hco hpre hphase hseed hclean] hr hss.
rewrite hr in hco hpre hphase hseed hclean.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // ?hr; eauto.
Qed.

Lemma state_inv_pre_table h x y : state_inv T C h ->
  get_heap h tcr_rev_loc = false -> x.1.1 \in get_heap h (seeds_loc T) ->
  state_inv T C (set_heap h (map_loc T) (setm (get_heap h (map_loc T)) x y)).
Proof.
move=> [hres hrec hrow hco hpre hphase hseed hclean] hr hx.
constructor; rewrite ?get_set_heap_eq !get_set_heap_neq // hr; eauto.
- move=> t m z ht.
  by move: (hco t m z ht); rewrite hr.
- move=> _ x' y'.
  rewrite setmE.
  case: eqP => [-> _|_ hy']; first exact: hx.
  exact: hpre hr x' y' hy'.
Qed.

Definition query_heap h t m y :=
  set_heap
    (set_heap
      (set_heap
        (set_heap h (tcr_tgts_loc T)
          (setm (get_heap h (tcr_tgts_loc T))
            (size (get_heap h (tcr_tws_loc T))) (t, m)))
        (tcr_tws_loc T) (rcons (get_heap h (tcr_tws_loc T)) t))
      (row_loc T) (((t, m), y) :: get_heap h (row_loc T)))
    (targets_loc T) (setm (get_heap h (targets_loc T)) t (m, y)).

Ltac tcr_heap :=
  repeat first [rewrite get_set_heap_eq |
    rewrite get_set_heap_neq; first by []].

Lemma state_inv_query h t m y : state_inv T C h -> C t ->
  get_heap h tcr_rev_loc = false -> t \notin get_heap h (tcr_tws_loc T) ->
  state_inv T C (query_heap h t m y).
Proof.
move=> hi hc hr ht.
have hf := target_fresh h t hi ht.
have hrf m' := row_fresh h t m' hi hc ht.
case: hi => hres hrec hrow hco hpre hphase hseed hclean.
constructor; rewrite /query_heap; tcr_heap; rewrite ?hr.
- move=> t0 m0 y0; rewrite setmE.
  case: eqP => [-> _|hn he].
  + by split => //; rewrite mem_rcons inE eqxx.
  + have [hc0 ht0] := hres t0 m0 y0 he.
    split => //.
    by rewrite mem_rcons inE ht0 orbT.
- move=> j t0 m0; rewrite setmE.
  case: eqP => [_ [<- <-]|_ he].
  + exists y; by rewrite setmE eqxx.
  + have [y0 hy0] := hrec j t0 m0 he.
    have hn : t0 != t.
    { apply/negP => /eqP ht0.
      by move: hy0; rewrite ht0 hf. }
    exists y0.
    by rewrite setmE (negbTE hn).
- move=> t0 m0 y0.
  rewrite /row_table plant_table_cons setmE /=.
  case: eqP => [[-> ->] [<-]|hn he].
  + right; by rewrite setmE eqxx.
  + have ht0 : t0 != t.
    { apply/negP => /eqP ht0.
      by move: he; rewrite ht0 -/(row_table T _) hrf. }
    have [hc0|hy0] := hrow t0 m0 y0 he; first by left.
    right; by rewrite setmE (negbTE ht0).
- move=> t0 m0 y0; rewrite setmE.
  case: eqP => [-> [<- <-]|hn he].
  + by rewrite /row_table plant_table_cons setmE /= eqxx.
  + rewrite /row_table plant_table_cons setmE /= xpair_eqE.
    have hn' : t0 != t by exact/eqP.
    rewrite (negbTE hn') /=.
    by move: (hco t0 m0 y0 he); rewrite hr.
- move=> _; exact: hpre hr.
- by [].
- by [].
- by [].
Qed.

Lemma state_inv_pre_row h t m y : state_inv T C h -> ~~ C t ->
  get_heap h tcr_rev_loc = false ->
  state_inv T C (set_heap h (row_loc T) (((t, m), y) :: get_heap h (row_loc T))).
Proof.
move=> [hres hrec hrow hco hpre hphase hseed hclean] hc hr.
constructor; tcr_heap; rewrite ?hr.
- exact: hres.
- exact: hrec.
- move=> t0 m0 y0.
  rewrite /row_table plant_table_cons setmE /=.
  case: eqP => [[-> ->] _|_ he]; first by left.
  exact: hrow t0 m0 y0 he.
- move=> t0 m0 y0 he.
  have [hc0 _] := hres t0 m0 y0 he.
  have hn : t0 != t.
  { apply/negP => /eqP heq.
    by move: hc0; rewrite heq (negbTE hc). }
  rewrite /row_table plant_table_cons setmE /= xpair_eqE (negbTE hn) /=.
  by move: (hco t0 m0 y0 he); rewrite hr.
- move=> _; exact: hpre hr.
- by [].
- by [].
- by [].
Qed.

Lemma state_inv_pre_seed h pp : state_inv T C h ->
  get_heap h tcr_rev_loc = false ->
  state_inv T C (set_heap h (tcr_pp_loc T) (Some pp)).
Proof.
move=> [hres hrec hrow hco hpre hphase hseed hclean] hr.
rewrite hr in hco hpre hphase hseed hclean.
constructor; tcr_heap; rewrite ?hr; eauto.
Qed.

Lemma splice_clean h pp x y : state_inv T C h ->
  get_heap h (tcr_pp_loc T) = Some pp -> ~~ bad T h ->
  getm (splice T pp (get_heap h (row_loc T)) (get_heap h (map_loc T))) x = Some y ->
  collision T (get_heap h (tcr_pp_loc T)) (get_heap h (targets_loc T)) x y = false.
Proof.
move=> hi hp hb.
case hr: (get_heap h tcr_rev_loc).
- rewrite (phase_row T C h hi hr) splice_nil.
  exact: (table_clean T C h hi hr hb x y).
- case: x => [[pp' t] m].
  case: (eqVneq pp' pp) => [->|hn].
  + rewrite splice_get_row.
    case he: (getm (row_table T (get_heap h (row_loc T))) (t, m)) => [z|].
    * move=> [<-].
      have [hc|ht] := row_class T C h hi t m z he.
      -- exact: (collision_outside h ((pp, t), m) z hi hc).
      -- by rewrite /collision hp ht /= !eqxx.
    * move=> hx.
      have hs := pre_seeds T C h hi hr ((pp, t), m) y hx.
      by move: hb; rewrite /bad hp hs orbT.
  + move=> _.
    rewrite /collision hp /=.
    case: (getm (get_heap h (targets_loc T)) t) => [[m0 y0]|] //.
    by rewrite (negbTE hn).
Qed.

Definition reveal_heap h pp :=
  set_heap
    (set_heap
      (set_heap h (map_loc T)
        (splice T pp (get_heap h (row_loc T)) (get_heap h (map_loc T))))
      (row_loc T) [::])
    tcr_rev_loc true.

Lemma state_inv_reveal h pp : state_inv T C h ->
  get_heap h (tcr_pp_loc T) = Some pp -> state_inv T C (reveal_heap h pp).
Proof.
move=> hi hp.
have hs := splice_clean h pp _ _ hi hp.
case: hi => hres hrec hrow hco hpre hphase hseed hclean.
constructor; rewrite /reveal_heap; tcr_heap.
- exact: hres.
- exact: hrec.
- by move=> t m y; rewrite /row_table emptymE.
- move=> t m y ht pp' hp'.
  have he : pp' = pp by move: hp'; rewrite hp => -[->].
  subst pp'.
  rewrite splice_get_row.
  have hc := hco t m y ht.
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

End Invariant.
