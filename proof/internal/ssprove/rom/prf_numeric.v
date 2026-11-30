(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_numeric

    The charged query log has length at most q, including aborted runs. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_state prf_invariant completion completed_invariant
  smud_shadow_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow.
#[local] Open Scope package_scope.

Section Numeric.
Context (F : khf) (key : kh_K F) (q : nat).

Definition prf_numeric (h : heap) : Prop :=
  (size (get_heap h (queries_loc F)) <= get_heap h count_loc)%nat /\
  (get_heap h count_loc <= q)%nat.

Definition prf_numeric_inv (h : heap) := prf_inv F key h /\ prf_numeric h.

Lemma prf_numeric_put h (l : Location) (v : l) :
  l.1 != (queries_loc F).1 -> l.1 != count_loc.1 ->
  prf_numeric h -> prf_numeric (set_heap h l v).
Proof.
move=> hq hc.
by rewrite /prf_numeric !get_set_heap_neq // eq_sym.
Qed.

Lemma prf_numeric_read x : completed_preserves prf_numeric (read_hash F x).
Proof.
apply: prf_read_preserves => h y hn.
exact: prf_numeric_put hn.
Qed.

Lemma prf_numeric_key : completed_preserves prf_numeric (get_key F).
Proof.
apply: prf_key_preserves => h k hn.
exact: prf_numeric_put hn.
Qed.

Lemma prf_numeric_query p m :
  completed_preserves prf_numeric (query_body F p false m).
Proof.
move=> h hn out.
rewrite /query_body.
cbn [bind completed_run].
rewrite completed_assert.
case: (_ < p)%nat; last by move=> /in_dunit ->.
rewrite completed_assert.
case: (m \notin _); last by move=> /in_dunit ->.
cbn [bind completed_run].
set s := set_heap h (prf_qs_loc F) _.
have hs : prf_numeric s by exact: prf_numeric_put hn.
apply: (completed_preserves_bind _ _ _ prf_numeric_key _ s hs out).
move=> k.
apply: completed_preserves_bind (completed_dist_preserves _ _) _.
move=> y h' hn' out' /= /in_dunit -> /=.
exact: prf_numeric_put hn'.
Qed.

Lemma prf_numeric_hash x : completed_preserves prf_numeric (hash_body F q x).
Proof.
move=> h hn out.
have [hcnt hq] := hn.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case hcap: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
apply: prf_numeric_read.
rewrite /prf_numeric get_set_heap_eq !(get_set_heap_neq _ (queries_loc F)) //.
by rewrite get_set_heap_eq !(get_set_heap_neq _ count_loc).
Qed.

Lemma prf_numeric_oracle p (o : opsig) (x : src o) :
  fhas (I_PRF_rom F) o ->
  completed_preserves prf_numeric_inv (resolve (prf_shadow_game F p q false) o x).
Proof.
move=> ho h [hi hn] out hout.
split; first exact: (prf_ideal_inv F key p q o x ho h hi out hout).
fmap_invert ho.
- rewrite shadow_query_resolve in hout.
  exact: (prf_numeric_query p x h hn out hout).
- rewrite shadow_hash_resolve in hout.
  exact: (prf_numeric_hash x h hn out hout).
Qed.

Lemma prf_numeric_adaptive (L : Locations) p
    (sepL : fseparate L (locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) :
  completed_preserves prf_numeric_inv (code_link c (prf_shadow_game F p q false)).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h [hi hn].
  have hs := notin_has_separate _ _ _ hl sepL.
  have hnot (l' : Location) : fhas (locations F) l' -> l.1 != l'.1.
  { move=> hl'.
    apply/negP => /eqP he.
    move/negP: hs; apply.
    rewrite he.
    exact: fhas_in hl'. }
  split.
  + apply: prf_inv_put => //; apply: hnot; rewrite /locations; fmap_solve.
  + apply: prf_numeric_put => //; apply: hnot; rewrite /locations; fmap_solve.
- move=> o ho x.
  exact: prf_numeric_oracle.
Qed.

End Numeric.
