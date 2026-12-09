(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_numeric

    Pre-revelation seed guesses and post-revelation candidates share q. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_semantics smtcr_phase smtcr_preservation
  grind grind_shadow grind_sticky grind_semantics smtcr_numeric
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_semantics grind_sticky.
#[local] Open Scope package_scope.

Section Numeric.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)) (q : nat).

Lemma numeric_mark x y : completed_preserves (numeric T q) (mark T Mb decode x y).
Proof.
move=> h hn out /= /in_dunit -> /=.
by apply: numeric_put hn.
Qed.

Lemma numeric_query prp cap p t m : completed_preserves (numeric T q)
    (query_body T Mb C anchor enc prp cap p false t m).
Proof.
apply: query_preserves; first exact: completed_ret_preserves.
- exact: numeric_row.
all: by move=> h v hn; apply: numeric_put hn.
Qed.

Lemma numeric_check b j m ctr : completed_preserves (numeric T q)
    (check_body T Mb decode C enc q b j m ctr).
Proof.
apply: check_preserves.
- exact: numeric_charge.
- exact: numeric_read.
- exact: numeric_mark.
Qed.

Lemma numeric_hash x : completed_preserves (numeric T q) (hash_body T Mb decode q x).
Proof.
move=> h hn out; rewrite shadow_hash_run.
case hq: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
have hs : numeric T q (hash_heap T h x).
{ move: hn => [hs hc].
  rewrite /numeric /hash_heap; tcr_heap.
  split => //.
  case: (get_heap h tcr_rev_loc) => /=; last exact: hs.
  exact: leq_trans hs (leqnSn _). }
case: (get_heap h tcr_rev_loc); last exact: (numeric_read T q x _ hs out).
apply: (completed_preserves_bind _ _ _ (numeric_read T q x) _ _ hs out) => y.
apply: completed_preserves_bind (numeric_mark x y) _ => u.
exact: completed_ret_preserves.
Qed.

Lemma numeric_oracle prp cap p b o x : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (numeric T q) (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: numeric_query.
- case: x; exact: numeric_reveal.
- case: x => j [m ctr]; exact: numeric_check.
- case: x => t m; exact: numeric_eval.
- exact: numeric_hash.
Qed.

End Numeric.
