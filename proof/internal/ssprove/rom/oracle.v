(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.oracle

    Present and missing-key equations for the public lazy random-function
    read in Shrincs.games. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Export games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Oracle.
Context (X Y : choice_type) (id : nat) (dY : dist Y).

Lemma rom_read_present (x : X) (y : Y) (h : heap) :
  getm (get_heap h (rom_map_loc X Y id)) x = Some y ->
  Pr_code (rom_read X Y id dY x) h = Pr_code (ret y) h.
Proof.
move=> hx.
by rewrite /rom_read Pr_code_get hx.
Qed.

Lemma rom_read_missing (x : X) (h : heap) :
  getm (get_heap h (rom_map_loc X Y id)) x = None ->
  Pr_code (rom_read X Y id dY x) h =
  Pr_code (y ← dY ;;
    #put (rom_map_loc X Y id) := setm (get_heap h (rom_map_loc X Y id)) x y ;;
    ret y) h.
Proof.
move=> hx.
by rewrite /rom_read Pr_code_get hx.
Qed.

End Oracle.
