(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_table

    Splicing the hidden implicit row into the public random-function table.
    Lookups at other seeds are unchanged; lookups at the selected seed
    first consult the implicit row. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import smud_shadow smtcr smtcr_shadow.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Table.
Context (T : thf).

Lemma splice_nil pp tab : splice T pp [::] tab = tab.
Proof. by []. Qed.

Lemma splice_cons pp e ps tab :
  splice T pp (e :: ps) tab =
  setm (splice T pp ps tab) (lift_entry T pp e).1 e.2.
Proof. by []. Qed.

Lemma splice_get_other pp ps tab x : x.1.1 != pp ->
  getm (splice T pp ps tab) x = getm tab x.
Proof.
move=> hx.
elim: ps => [|[[t m] y] ps ih] //=.
rewrite setmE /=.
have hn : x != ((pp, t), m).
{ apply/negP => /eqP he.
  by move: hx; rewrite he /= eqxx. }
by rewrite (negbTE hn).
Qed.

Lemma splice_get_row pp ps tab t m :
  getm (splice T pp ps tab) ((pp, t), m) =
  match getm (row_table T ps) (t, m) with
  | Some y => Some y
  | None => getm tab ((pp, t), m)
  end.
Proof.
elim: ps => [|[[t0 m0] y] ps ih].
- by rewrite /row_table emptymE.
- rewrite splice_cons /row_table plant_table_cons !setmE /lift_entry /=.
  rewrite !xpair_eqE eqxx /=.
  by case: ((t == t0) && (m == m0)).
Qed.

Lemma splice_empty_row pp ps tab : row_table T ps = emptym ->
  splice T pp ps tab = tab.
Proof.
move=> hr.
apply/eq_fmap => -[[pp' t] m].
case: (eqVneq pp' pp) => [->|hn].
- by rewrite splice_get_row hr emptymE.
- exact: splice_get_other.
Qed.

Lemma splice_idempotent pp ps tab :
  splice T pp ps (splice T pp ps tab) = splice T pp ps tab.
Proof.
apply/eq_fmap => -[[pp' t] m].
case: (eqVneq pp' pp) => [->|hn].
- rewrite !splice_get_row.
  by case: (getm (row_table T ps) (t, m)).
- by rewrite !splice_get_other.
Qed.

Lemma splice_set_other pp ps tab x y : x.1.1 != pp ->
  splice T pp ps (setm tab x y) = setm (splice T pp ps tab) x y.
Proof.
move=> hx.
rewrite /splice.
apply: plant_table_set.
apply/negP => /mapP [e he hx'].
move/mapP: he => [e0 _ he].
by move: hx; rewrite hx' he /lift_entry /= eqxx.
Qed.

End Table.
