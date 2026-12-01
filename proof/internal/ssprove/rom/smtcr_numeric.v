(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_numeric

    Pre-revelation seed guesses and post-revelation candidates share q. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_semantics smtcr_phase smtcr_preservation
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Numeric.
Context (T : thf) (q : nat).

Definition numeric h : Prop :=
  (size (get_heap h (seeds_loc T)) <= get_heap h count_loc)%nat /\
  (get_heap h count_loc <= q)%nat.

Lemma numeric_put h l v : l.1 != (seeds_loc T).1 -> l.1 != count_loc.1 ->
  numeric h -> numeric (set_heap h l v).
Proof. move=> hs hc; rewrite /numeric !get_set_heap_neq //; by rewrite eq_sym. Qed.

Lemma numeric_read x : completed_preserves numeric (read_hash T x).
Proof.
move=> h hn out; rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hn.
move: ho => /in_dunit -> /=.
by apply: numeric_put hn.
Qed.

Lemma numeric_row x : completed_preserves numeric (read_row T false x).
Proof.
move=> h hn out; rewrite /read_row /=.
case: (getm (row_table T (get_heap h (row_loc T))) x) => [y|];
  first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hn.
move: ho => /in_dunit -> /=.
by apply: numeric_put hn.
Qed.

Lemma numeric_seed : completed_preserves numeric (get_pp T).
Proof.
move=> h hn out; rewrite /get_pp /=.
case: (get_heap h (tcr_pp_loc T)) => [pp|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[pp ho]]; first exact: hn.
move: ho => /in_dunit -> /=.
by apply: numeric_put hn.
Qed.

Lemma numeric_mark x y : completed_preserves numeric (mark T x y).
Proof.
move=> h hn out /= /in_dunit -> /=.
by apply: numeric_put hn.
Qed.

Lemma numeric_charge : completed_preserves numeric (rom_charge 4101 q).
Proof.
move=> h hn out; rewrite /rom_charge /= completed_assert.
case hq: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
move=> /in_dunit -> /=.
move: hn => [hs hc].
rewrite /numeric get_set_heap_neq // get_set_heap_eq.
split => //; exact: leq_trans hs (leqnSn _).
Qed.

Lemma numeric_query C p t m : completed_preserves numeric (query_body T C p false t m).
Proof.
rewrite /query_body.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tws.
apply: completed_assert_preserves.
apply: completed_assert_preserves.
apply: completed_get_preserves => tgts.
apply: completed_put_preserves; first by move=> h hn; apply: numeric_put hn.
apply: completed_put_preserves; first by move=> h hn; apply: numeric_put hn.
apply: completed_preserves_bind (numeric_row (t, m)) _ => y.
apply: completed_get_preserves => targets.
apply: completed_put_preserves; first by move=> h hn; apply: numeric_put hn.
exact: completed_ret_preserves.
Qed.

Lemma numeric_flush pp : completed_preserves numeric (flush T false pp).
Proof.
move=> h hn out /= /in_dunit -> /=.
apply: numeric_put; try by [].
by apply: numeric_put hn.
Qed.

Lemma numeric_reveal : completed_preserves numeric
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind numeric_seed _ => pp.
apply: completed_preserves_bind (numeric_flush pp) _ => u.
apply: completed_put_preserves; first by move=> h hn; apply: numeric_put hn.
exact: completed_ret_preserves.
Qed.

Lemma numeric_eval C t m : completed_preserves numeric
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then pp ← get_pp T ;; read_hash T ((pp, t), m)
      else read_row T false (t, m)).
Proof.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
case: r; last exact: numeric_row.
apply: completed_preserves_bind numeric_seed _ => pp.
exact: numeric_read.
Qed.

Lemma numeric_check b j m : completed_preserves numeric (check_body T q b j m).
Proof.
rewrite /check_body.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tgts.
case: (getm tgts j) => [[t m0]|]; last exact: completed_ret_preserves.
apply: completed_preserves_bind numeric_charge _ => u.
apply: completed_preserves_bind numeric_seed _ => pp.
apply: completed_preserves_bind (numeric_read ((pp, t), m)) _ => y.
apply: completed_preserves_bind (numeric_mark ((pp, t), m) y) _ => u'.
apply: completed_preserves_bind (numeric_read ((pp, t), m0)) _ => y0.
exact: completed_ret_preserves.
Qed.

Lemma numeric_hash x : completed_preserves numeric (hash_body T q x).
Proof.
move=> h hn out; rewrite shadow_hash_run.
case hq: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
have hs : numeric (hash_heap T h x).
{ move: hn => [hs hc].
  rewrite /numeric /hash_heap; tcr_heap.
  split => //.
  case: (get_heap h tcr_rev_loc) => /=; last exact: hs.
  exact: leq_trans hs (leqnSn _). }
case: (get_heap h tcr_rev_loc); last exact: (numeric_read x _ hs out).
apply: (completed_preserves_bind _ _ _ (numeric_read x) _ _ hs out) => y.
apply: completed_preserves_bind (numeric_mark x y) _ => u.
exact: completed_ret_preserves.
Qed.

Lemma numeric_oracle C p b o x : fhas (I_SMTCR_rom T) o ->
  completed_preserves numeric (resolve (shadow_game T C p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: numeric_query.
- case: x; exact: numeric_reveal.
- case: x => j m; exact: numeric_check.
- case: x => t m; exact: numeric_eval.
- exact: numeric_hash.
Qed.

End Numeric.
