(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_query

    A target query reserves its slice before scanning. Every read remains
    in that slice and preserves earlier targets. Success records the
    certified cached output; exhaustion leaves the invariant intact. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_search grind_shadow grind_state grind_invariant
  smud_shadow smtcr_shadow smtcr_table smtcr_state smtcr_invariant
  smtcr_seed_kernel completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state grind_invariant.
#[local] Open Scope package_scope.

Section Query.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, m)).
Context (prp : th_N T -> bool).

Lemma shadow_row_frame x h out (l : Location) : l.1 != (row_loc T).1 ->
  out \in dinsupp (completed_run (read_row T false x) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hl.
eapply (completed_frame_get [fmap row_loc T] l (get_heap h l)).
- move=> l' hl'; fmap_invert hl'; exact: hl.
- rewrite /read_row; ssprove_valid.
- by [].
Qed.

Lemma shadow_search_frame t m cs h out (l : Location) : l.1 != (row_loc T).1 ->
  out \in dinsupp (completed_run (search T Mb C enc prp false t m cs) h) ->
  get_heap out.2 l = get_heap h l.
Proof.
move=> hl.
eapply (completed_frame_get [fmap row_loc T] l (get_heap h l)).
- move=> l' hl'; fmap_invert hl'; exact: hl.
- apply: grind_scan.search_valid => x.
  rewrite /read_row; ssprove_valid.
- by [].
Qed.

Lemma shadow_row_inv h x out : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = false ->
  (match decode x with
   | Some (a, m) => getm (get_heap h (owners_loc T Mb)) a = Some m
   | None => True
   end) ->
  out \in dinsupp (completed_run (read_row T false x) h) ->
  state_inv T Mb C anchor enc decode out.2.
Proof.
move=> hi hr hd.
rewrite /read_row /=.
case he: (getm (row_table T (get_heap h (row_loc T))) x) => [y|];
  first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hi.
move: ho => /in_dunit -> /=.
exact: state_inv_pre_row hi hr he hd.
Qed.

Definition query_inv t m h := state_inv T Mb C anchor enc decode h /\
  get_heap h tcr_rev_loc = false /\
  getm (get_heap h (owners_loc T Mb)) (anchor t) = Some m.

Lemma shadow_search_inv t m cs : C t ->
  completed_preserves (query_inv t m) (search T Mb C enc prp false t m cs).
Proof.
move=> hc.
apply: grind_search.search_preserves => i hci h [hi [hr ho]] out hout.
have hf l (hl : l.1 != (row_loc T).1) := shadow_row_frame (enc t m i) h out l hl hout.
split.
- apply: shadow_row_inv hi hr _ hout.
  by rewrite (decode_enc t m i hc hci).
- split; by rewrite hf.
Qed.

Context (hN : LosslessCode (th_dN T)).

Lemma shadow_row_answer x h y s :
  (Some y, s) \in dinsupp (completed_run (read_row T false x) h) ->
  getm (row_table T (get_heap s (row_loc T))) x = Some y.
Proof.
rewrite /read_row /=.
case he: (getm (row_table T (get_heap h (row_loc T))) x) => [z|].
- by move=> /in_dunit [-> ->].
- rewrite completed_dist_bind //.
  move=> /dinsupp_dlet [z hz ho].
  move: ho; rewrite -in_dinsupp => /in_dunit [-> ->].
  by rewrite get_set_heap_eq /row_table plant_table_cons setmE eqxx.
Qed.

Lemma shadow_search_answer t m cs h y i s : C t -> query_inv t m h ->
  (Some (Some (y, i)), s) \in dinsupp
    (completed_run (search T Mb C enc prp false t m cs) h) ->
  i \in cs /\ C (enc t m i).1 /\ prp y /\
    getm (row_table T (get_heap s (row_loc T))) (enc t m i) = Some y.
Proof.
move=> hc hi hout.
eapply (grind_search.search_answer T C Mb enc prp (read_row T false)
  (query_inv t m) t m _
  (fun h x y => getm (row_table T (get_heap h (row_loc T))) x = Some y)
  _ cs h y i s).
- exact: hi.
- exact: hout.
Unshelve.
- move=> j hcj h' [hi' [hr' ho']] out hout'.
  have hf l (hl : l.1 != (row_loc T).1) := shadow_row_frame (enc t m j) h' out l hl hout'.
  split.
  + apply: shadow_row_inv hi' hr' _ hout'.
    by rewrite (decode_enc t m j hc hcj).
  + split; by rewrite hf.
- move=> j h' z s' _ _; exact: shadow_row_answer.
Qed.

Lemma shadow_query_inv cap p t m :
  completed_preserves (state_inv T Mb C anchor enc decode)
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
set s := reserve_heap T Mb h (anchor t) m.
have hs : query_inv t m s.
{ split; first exact: state_inv_reserve hi ha.
  split; rewrite /s /reserve_heap; tcr_heap; first exact: hr.
  by rewrite setmE eqxx. }
have ht : getm (get_heap s (targets_loc T Mb)) (anchor t) = None.
{ rewrite /s /reserve_heap; tcr_heap.
  exact: target_fresh hi ha. }
cbn [bind].
rewrite completed_run_bind.
move=> /dinsupp_dlet [[[found|] h'] hfound hout].
- have hs' := shadow_search_inv t m (iota 0 cap) hc s hs (Some found, h') hfound.
  have hf l (hl : l.1 != (row_loc T).1) :=
    shadow_search_frame t m (iota 0 cap) s (Some found, h') l hl hfound.
  case: found hfound hout hs' hf => [[y i]|] hfound hout [hi' [hr' ho']] hf.
  + have [_ [hci [_ hy]]] := shadow_search_answer t m (iota 0 cap) s y i h' hc hs hfound.
    move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    tcr_heap.
    apply: state_inv_target hi' hr' hc hci ho' _ hy.
    by rewrite hf.
  + move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
    exact: hi'.
- have hs' := shadow_search_inv t m (iota 0 cap) hc s hs (None, h') hfound.
  move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: hs'.1.
Qed.

End Query.
