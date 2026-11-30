(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud

    Random-oracle SM-UD. Relative to [SMUD_game], every [th_eval] is
    replaced by a read from one lazy random-function table. HASH accepts
    an explicit public parameter and charges the separate budget [q].
    The challenge cap [p], distinct-tweak reservation, revelation rule,
    and free EVAL outside the whole static class are unchanged. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.

Import PackageNotation smud.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module smud_rom.

Definition HASH : nat := 4002.

Section Game.
Context (T : thf) (target_class : th_T T -> bool) (p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) 4000.
Definition count_loc := rom_count_loc 4001.
Definition locations :=
  [fmap ud_pp_loc T; ud_tws_loc T; ud_rev_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) 4000 (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (ud_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (ud_pp_loc T) := Some pp ;;
      ret pp
  end.

#[export] Instance read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof.
rewrite /read_hash /rom_read /locations /map_loc.
ssprove_valid.
Qed.

#[export] Instance get_pp_valid (I : Interface) :
  ValidCode locations I get_pp.
Proof.
rewrite /get_pp /locations.
ssprove_valid.
Qed.

#[export] Instance charge_valid (I : Interface) :
  ValidCode locations I (rom_charge 4001 q).
Proof.
rewrite /rom_charge /locations /count_loc.
ssprove_valid.
Qed.

Definition I_SMUD_rom := [interface
  [ UQUERY ] : { th_T T ~> th_N T };
  [ UGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

Definition SMUD_rom (b : bool) : game I_SMUD_rom :=
  [package locations;
    [ UQUERY ] : { th_T T ~> th_N T } (t) {
      #assert (target_class t) ;;
      revealed ← get ud_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get (ud_tws_loc T) ;;
      #assert (size tws < p)%nat ;;
      #assert (t \notin tws) ;;
      #put (ud_tws_loc T) := rcons tws t ;;
      if b then
        pp ← get_pp ;;
        x ← th_dM T ;;
        read_hash ((pp, t), x)
      else
        y ← th_dN T ;;
        ret y
    };
    [ UGETPP ] : { 'unit ~> th_PP T } (_) {
      pp ← get_pp ;;
      #put ud_rev_loc := true ;;
      ret pp
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      pp ← get_pp ;;
      read_hash ((pp, t), m)
    };
    [ HASH ] : { hash_input ~> th_N T } (x) {
      rom_charge 4001 q ;;
      read_hash x
    }
  ].

End Game.
End smud_rom.
