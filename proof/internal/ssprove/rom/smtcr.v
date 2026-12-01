(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr

    Oracle resolution equations for the public random-oracle SM-TCR
    experiment in Shrincs.games. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.

Import PackageNotation smtcr smtcr_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Lemma smtcr_query_resolve b t m :
  resolve (SMTCR_rom T C p q b) (TQUERY, (th_T T × th_M T, th_N T)) (t, m) =
  query_body T C p t m.
Proof. by rewrite /SMTCR_rom /resolve /= coerce_kleisliE. Qed.

Lemma smtcr_check_resolve b j m :
  resolve (SMTCR_rom T C p q b) (CHECK, ('nat × th_M T, 'bool)) (j, m) =
  check_body T q b j m.
Proof. by rewrite /SMTCR_rom /resolve /= coerce_kleisliE. Qed.

End Game.
