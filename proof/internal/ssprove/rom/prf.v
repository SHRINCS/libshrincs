(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf

    Random-oracle PRF. Relative to [PRF_game], real evaluations read one
    lazy random-function table indexed by key and message. The additional
    HASH oracle reads that same table under an explicit key, charging [q].
    FQUERY retains its distinct-message rule and cap [p]. Only the real
    branch samples the hidden key. Every aborting protocol check precedes
    the game bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.

Import PackageNotation prf.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module prf_rom.

Definition HASH : nat := 4102.

Section Game.
Context (F : khf).

Definition hash_input : choice_type := kh_K F × kh_M F.
Definition map_loc := rom_map_loc hash_input (kh_N F) 4100.
Definition count_loc := rom_count_loc 4101.
Definition locations :=
  [fmap prf_k_loc F; prf_qs_loc F; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (kh_N F) :=
  rom_read hash_input (kh_N F) 4100 (kh_dN F) x.

Definition get_key : raw_code (kh_K F) :=
  ko ← get (prf_k_loc F) ;;
  match ko with
  | Some k => ret k
  | None =>
      k ← kh_dK F ;;
      #put (prf_k_loc F) := Some k ;;
      ret k
  end.

#[export] Instance read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

#[export] Instance get_key_valid (I : Interface) :
  ValidCode locations I get_key.
Proof. rewrite /get_key /locations; ssprove_valid. Qed.

#[export] Instance charge_valid (I : Interface) q :
  ValidCode locations I (rom_charge 4101 q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_PRF_rom := [interface
  [ FQUERY ] : { kh_M F ~> kh_N F };
  [ HASH ] : { hash_input ~> kh_N F }
].

Definition PRF_rom (p q : nat) (b : bool) : game I_PRF_rom :=
  [package locations;
    [ FQUERY ] : { kh_M F ~> kh_N F } (m) {
      ms ← get (prf_qs_loc F) ;;
      #assert (size ms < p)%nat ;;
      #assert (m \notin ms) ;;
      #put (prf_qs_loc F) := rcons ms m ;;
      if b then
        k ← get_key ;;
        read_hash (k, m)
      else
        y ← kh_dN F ;;
        ret y
    };
    [ HASH ] : { hash_input ~> kh_N F } (x) {
      rom_charge 4101 q ;;
      read_hash x
    }
  ].

End Game.
End prf_rom.
