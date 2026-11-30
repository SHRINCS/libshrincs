(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_memo

    Recording hidden messages and recording their random-function images
    are perfectly equivalent, for every adaptive adversary. The table
    invariant makes the public CHECK's recorded-message read a cache hit. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smpre smpre_cached smpre_memo_state smpre_memo_oracles.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma smpre_memo_perfect T C p q b :
  perfect (smpre_rom.I_SMPRE_rom T) (smpre_rom.SMPRE_rom T C p q b)
    (smpre_cached.SMPRE_cached T C p q b).
Proof.
eapply prove_perfect.
eapply (eq_rel_perf_ind _ _ (memo_inv T)).
- constructor; [exact: memo_INV | exact: memo_empty].
- move=> id S U x hx; fmap_invert hx.
  + exact: r_memo_query.
  + case: x; exact: r_memo_getpp.
  + case: x => j m; exact: r_memo_check.
  + case: x => t m; exact: r_memo_eval.
  + exact: r_memo_hash.
Qed.
