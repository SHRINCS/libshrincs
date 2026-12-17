(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.query

    Reservation precedes the scan, including when it exhausts the cap.
    The fresh anchor has no entries in the hidden row. A successful scan
    installs its accepted output and certifies the other cached entries
    with [search_rejected]. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_search grind_shadow
  smud_shadow smtcr_shadow smtcr_table smtcr_state smtcr_invariant
  smtcr_seed_kernel completion completed_invariant.
From Shrincs.internal.ssprove.rom Require Import grind_query.
From Shrincs.internal.ssprove.suf.grind Require Import shadow state prefix.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow.
Import strong_shadow.
#[local] Open Scope package_scope.

Section Query.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)) (prp : th_N T -> bool).

Definition reserve_heap h a :=
  set_heap h (tcr_tws_loc T) (rcons (get_heap h (tcr_tws_loc T)) a).

Lemma state_inv_reserve h a : state_inv T Mb C anchor enc decode prp h ->
  state_inv T Mb C anchor enc decode prp (reserve_heap h a).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /reserve_heap; tcr_heap.
- move=> a0 x y ht.
  by rewrite mem_rcons inE (hres a0 x y ht) orbT.
- exact: hsel.
- exact: hrec.
- move=> x y a0 z hx hd.
  have [ha hp] := hrow x y a0 z hx hd.
  by rewrite mem_rcons inE ha orbT.
- exact: hco.
- exact: hpre.
- exact: hphase.
- exact: hseed.
- move=> hr hb x y hx.
  move: hb; rewrite /bad; tcr_heap; move=> hb.
  exact: hclean hr hb x y hx.
Qed.

Definition unselected h x :=
  forall a z, decode x = Some (a, z) ->
    a \in get_heap h (tcr_tws_loc T) /\
    getm (get_heap h (targets_loc T (row_input T))) a = None.

Lemma state_inv_pre_row h x y : state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = false ->
  getm (row_table T (get_heap h (row_loc T))) x = None ->
  unselected h x ->
  state_inv T Mb C anchor enc decode prp
    (set_heap h (row_loc T) ((x, y) :: get_heap h (row_loc T))).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean] hr hx hd.
constructor; tcr_heap; rewrite ?hr.
- exact: hres.
- exact: hsel.
- exact: hrec.
- move=> x0 y0 a z.
  rewrite /row_table plant_table_cons setmE /=.
  case: eqP => [-> _ he|_ hy he]; last exact: hrow x0 y0 a z hy he.
  have [ha hf] := hd a z he.
  split => // x' y'; by rewrite hf.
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
    (targets_loc T (row_input T))
      (setm (get_heap h (targets_loc T (row_input T))) (anchor t) (enc t m i, y)).

Lemma state_inv_target h j t m i y : state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = false -> C t -> C (enc t m i).1 -> prp y ->
  anchor t \in get_heap h (tcr_tws_loc T) ->
  getm (get_heap h (targets_loc T (row_input T))) (anchor t) = None ->
  cached T h (enc t m i) y ->
  (forall x v z, cached T h x v -> decode x = Some (anchor t, z) ->
    z != enc t m i -> ~~ prp v) ->
  state_inv T Mb C anchor enc decode prp (target_heap h j t m i y).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean]
  hr hc hce hp ha hf hy hrej.
constructor; rewrite /target_heap; tcr_heap; rewrite ?hr.
- move=> a x v; rewrite setmE.
  case: eqP => [-> _|_ hh]; first exact: ha.
  exact: hres a x v hh.
- move=> a x v; rewrite setmE.
  case: eqP => [_ [_ <-]|_ hh]; first exact: hp.
  exact: hsel a x v hh.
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
- move=> x v a z hx hd.
  have [ha' hp'] := hrow x v a z hx hd.
  split; first exact: ha'.
  move=> x0 y0; rewrite setmE.
  case: eqP => [he [<- _]|_ ht]; last exact: hp' x0 y0 ht.
  subst a; exact: hrej x v z hx hd.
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

Lemma shadow_row_inv h x out : state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = false ->
  unselected h x ->
  out \in dinsupp (completed_run (read_row T false x) h) ->
  state_inv T Mb C anchor enc decode prp out.2.
Proof.
move=> hi hr hd.
rewrite /read_row /=.
case he: (getm (row_table T (get_heap h (row_loc T))) x) => [y|];
  first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hi.
move: ho => /in_dunit -> /=.
exact: state_inv_pre_row hi hr he hd.
Qed.

Definition query_inv t h := state_inv T Mb C anchor enc decode prp h /\
  get_heap h tcr_rev_loc = false /\
  anchor t \in get_heap h (tcr_tws_loc T) /\
  getm (get_heap h (targets_loc T (row_input T))) (anchor t) = None.

Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, enc t m i)).
Context (hN : LosslessCode (th_dN T)).

Lemma trial_inv t m i : C t -> C (enc t m i).1 ->
  completed_preserves (query_inv t) (read_row T false (enc t m i)).
Proof.
move=> hc hci h [hi [hr [ha ht]]] out hout.
have hf l (hl : l.1 != (row_loc T).1) :=
  shadow_row_frame T (enc t m i) h out l hl hout.
split.
- apply: shadow_row_inv hi hr _ hout.
  by move=> a z; rewrite (decode_enc t m i hc hci) => -[<- _].
- by rewrite !hf.
Qed.

Lemma shadow_query_inv cap p t m :
  completed_preserves (state_inv T Mb C anchor enc decode prp)
    (query_body T Mb C anchor enc prp cap p false t m).
Proof.
move=> h hi out.
rewrite /query_body completed_assert.
case hc: (C t); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case hr: (get_heap h tcr_rev_loc); first by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case hcap: (size (get_heap h (tcr_tws_loc T)) < p)%nat; last by move=> /in_dunit ->.
rewrite completed_assert.
case ha: (anchor t \notin get_heap h (tcr_tws_loc T)); last by move=> /in_dunit ->.
cbn [completed_run].
tcr_heap.
set s := reserve_heap h (anchor t).
have hs : query_inv t s.
{ split; first exact: state_inv_reserve.
  rewrite /s /reserve_heap; tcr_heap.
  by rewrite hr mem_rcons inE eqxx (target_fresh T Mb C anchor enc decode prp h _ hi ha). }
have hf x v z : cached T s x v -> decode x = Some (anchor t, z) -> False.
{ rewrite /cached /s /reserve_heap get_set_heap_neq //.
  move=> hx hd.
  have [hu _] := row_prefix T Mb C anchor enc decode prp h hi x v _ z hx hd.
  by move: ha; rewrite hu. }
have hs' : completed_preserves (query_inv t)
    (search T Mb C enc prp false t m (iota 0 cap)).
{ apply: search_preserves => i hci; exact: trial_inv. }
cbn [bind].
rewrite completed_run_bind.
move=> /dinsupp_dlet [[[found|] h'] hfound hout].
- have hh : query_inv t h' := hs' s hs (Some found, h') hfound.
  have [hi' [hr' [ha' ht']]] := hh.
  case: found hfound hout => [[y i]|] hfound hout; last by
    move: hout; rewrite -in_dinsupp => /in_dunit ->.
  have hw := grind_search.search_answer T C Mb enc prp (read_row T false)
    (query_inv t) t m (fun j hj => trial_inv t m j hc hj)
    (fun h x v => cached T h x v)
    (fun j h v k _ _ => shadow_row_answer T hN (enc t m j) h v k)
    (iota 0 cap) s y i h' hs hfound.
  have [_ [hci [hp hy]]] := hw.
  move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
  tcr_heap.
  apply: (state_inv_target h' _ t m i y hi' hr' hc hci hp ha' ht' hy).
  exact: (search_rejected T Mb C enc prp t m hN anchor decode
    decode_enc cap s y i h' hc hf hfound).
- have [hi' _] := hs' s hs (None, h') hfound.
  by move: hout; rewrite -in_dinsupp => /in_dunit ->.
Qed.

End Query.
