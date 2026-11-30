(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx

    Random-oracle TCRX. Relative to TCRX_game, every evaluation reads one
    shared lazy table and HASH exposes that table at explicit public seeds.
    Partner-orbit reservation, target cap p and the win test are unchanged.
    XCHECK evaluates only when its class, orbit and different-message tests
    pass. Such a call charges one candidate evaluation to the shared cap q;
    the recorded target read is cached. All aborting reads and the charge
    precede the game bit. EVAL outside the whole static class stays free. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.

Import PackageNotation tcrx.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module tcrx_rom.

Definition HASH : nat := 4302.
Definition map_id : nat := 4300.
Definition count_id : nat := 4301.

Section Game.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap tcrx_pp_loc T; tcrx_tgts_loc T;
  tcrx_tws_loc T; tcrx_rev_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) map_id (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (tcrx_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (tcrx_pp_loc T) := Some pp ;;
      ret pp
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_TCRX_rom := [interface
  [ XQUERY ] : { th_T T × th_M T ~> th_N T };
  [ XGETPP ] : { 'unit ~> th_PP T };
  [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

(* As in SMTCR_rom, explicit validity avoids typeclass search through
   opaque lazy-table helpers. *)
Definition TCRX_rom (b : bool) : game I_TCRX_rom.
Proof.
notypeclasses refine [package locations;
  [ XQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert (C t) ;;
    revealed ← get tcrx_rev_loc ;;
    #assert ~~ revealed ;;
    tws ← get (tcrx_tws_loc T) ;;
    #assert (size tws < p)%nat ;;
    #assert (t \notin tws) ;;
    #assert (partner t \notin tws) ;;
    tgts ← get (tcrx_tgts_loc T) ;;
    #put (tcrx_tgts_loc T) := setm tgts (size tws) (t, m) ;;
    #put (tcrx_tws_loc T) := rcons tws t ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ XGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put tcrx_rev_loc := true ;;
    ret pp
  };
  [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool } '(j, (t, m)) {
    revealed ← get tcrx_rev_loc ;;
    #assert revealed ;;
    pp ← getSome (tcrx_pp_loc T) ;;
    tgts ← get (tcrx_tgts_loc T) ;;
    match getm tgts j with
    | None => ret false
    | Some (t0, m0) =>
        if C t && ((t == t0) || (t == partner t0)) && (m != m0) then
          rom_charge count_id q ;;
          y ← read_hash ((pp, t), m) ;;
          y0 ← read_hash ((pp, t0), m0) ;;
          ret (if b then y == y0 else false)
        else ret false
    end
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ (C t) ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ HASH ] : { hash_input ~> th_N T } (x) {
    rom_charge count_id q ;;
    read_hash x
  }
].
ssprove_valid.
all: first [exact: get_pp_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

End Game.
End tcrx_rom.
