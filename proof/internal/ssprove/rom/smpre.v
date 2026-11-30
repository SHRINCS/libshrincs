(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre

    Random-oracle SM-PRE. The target cap, distinct-tweak reservation,
    revelation rule and preimage test are those of SMPRE_game. The game
    caches each returned target image instead of retaining its hidden
    input and re-evaluating that input at CHECK. All evaluations read one
    immutable lazy random function. HASH and each CHECK with an existing
    target share the enforced budget q; the charge and candidate read
    precede the game bit. EVAL outside the entire class remains free.

    The seed, phase, reservation and random-function infrastructure is
    shared with the SM-UD implementation; no proof transcripts are stored. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud.

Import PackageNotation smud smpre smud_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module smpre_rom.
Definition HASH : nat := 4302.

Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition targets_loc := mkloc 4305 (emptym : chMap 'nat (th_T T × th_N T)).
Definition locations :=
  [fmap ud_pp_loc T; ud_tws_loc T; ud_rev_loc;
    map_loc T; count_loc; targets_loc].

#[export] Instance smpre_read_valid (I : Interface) x :
  ValidCode locations I (read_hash T x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.
#[export] Instance smpre_seed_valid (I : Interface) :
  ValidCode locations I (get_pp T).
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.
#[export] Instance smpre_charge_valid (I : Interface) :
  ValidCode locations I (rom_charge 4001 q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_SMPRE_rom := [interface
  [ PQUERY ] : { th_T T ~> th_N T };
  [ PGETPP ] : { 'unit ~> th_PP T };
  [ PCHECK ] : { 'nat × th_M T ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input T ~> th_N T }
].

(* The explicit validity proof avoids unbounded typeclass search through
   the five-oracle package and the dependent target-lookup branches. *)
Definition SMPRE_rom (b : bool) : game I_SMPRE_rom.
Proof.
notypeclasses refine [package locations;
    [ PQUERY ] : { th_T T ~> th_N T } (t) {
      #assert (C t) ;;
      revealed ← get ud_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get (ud_tws_loc T) ;;
      #assert (size tws < p)%nat ;;
      #assert (t \notin tws) ;;
      #put (ud_tws_loc T) := rcons tws t ;;
      pp ← get_pp T ;;
      x ← th_dM T ;;
      y ← read_hash T ((pp, t), x) ;;
      tgts ← get targets_loc ;;
      #put targets_loc := setm tgts (size tws) (t, y) ;;
      ret y
    };
    [ PGETPP ] : { 'unit ~> th_PP T } (_) {
      pp ← get_pp T ;;
      #put ud_rev_loc := true ;;
      ret pp
    };
    [ PCHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
      revealed ← get ud_rev_loc ;;
      #assert revealed ;;
      tgts ← get targets_loc ;;
      match getm tgts j with
      | Some (t, y0) =>
          pp ← get_pp T ;;
          rom_charge 4001 q ;;
          y ← read_hash T ((pp, t), m) ;;
          ret (if b then y == y0 else false)
      | None => ret false
      end
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (C t) ;;
      pp ← get_pp T ;;
      read_hash T ((pp, t), m)
    };
    [ HASH ] : { hash_input T ~> th_N T } (x) {
      rom_charge 4001 q ;;
      read_hash T x
    }
  ].
ssprove_valid.
all: first [exact: smpre_read_valid | exact: smpre_seed_valid | exact: smpre_charge_valid].
Defined.

End Game.
End smpre_rom.
