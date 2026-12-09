(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_raw_state

    The raw game also stores its seed before setting the reveal flag. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_search grind_seed smtcr_sticky completion completed_invariant.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr stcrp_rom.
#[local] Open Scope package_scope.

Section State.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T).

Lemma raw_ready_query prp cap p t m : completed_preserves (ready T)
    (query_body T C Mb enc prp cap p t m).
Proof.
rewrite /query_body.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tws.
apply: completed_assert_preserves.
apply: completed_assert_preserves.
apply: completed_preserves_bind (ready_seed T) _ => pp.
apply: completed_preserves_bind.
- apply: search_preserves => i hc; exact: ready_read.
- move=> [[y i]|].
  + apply: completed_get_preserves => tgts.
    apply: completed_put_preserves; first by move=> h hi; apply: ready_put hi.
    apply: completed_put_preserves; first by move=> h hi; apply: ready_put hi.
    exact: completed_ret_preserves.
  + apply: completed_assert_preserves.
    apply: completed_preserves_bind (ready_read T _) _ => y.
    exact: completed_ret_preserves.
Qed.

Lemma raw_ready_check q b j m ctr : completed_preserves (ready T)
    (check_body T C Mb enc q b j m ctr).
Proof.
rewrite /check_body.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tgts.
case: (getm tgts j) => [[t [m0 i0]]|]; last exact: completed_ret_preserves.
case: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (m != m0));
  last exact: completed_ret_preserves.
apply: completed_preserves_bind (ready_charge T q) _ => u.
apply: completed_preserves_bind (ready_seed T) _ => pp.
apply: completed_preserves_bind (ready_read T _) _ => y.
apply: completed_preserves_bind (ready_read T _) _ => y0.
exact: completed_ret_preserves.
Qed.

Lemma raw_ready_oracle prp cap p q b o x : fhas (I_STCRP_rom T Mb) o ->
  completed_preserves (ready T) (resolve (STCRP_rom T C Mb enc prp cap p q b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /STCRP_rom /resolve /= coerce_kleisliE.
- case: x => t m; exact: raw_ready_query.
- case: x; exact: ready_reveal.
- case: x => j [m ctr]; exact: raw_ready_check.
- apply: completed_preserves_bind (ready_charge T q) _ => u; exact: ready_read.
Qed.
End State.
