(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre

    Random-oracle SM-PRE follows SMPRE_game's message commitment order
    and uses its pre_* protocol state. All function evaluations share one
    immutable lazy table. HASH and each CHECK with an existing target
    share q; CHECK charges once, reads the candidate and the recorded
    message, then branches on the bit. The recorded-message read is a
    table hit. EVAL outside the static class is free and uncounted. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud.

Import PackageNotation smpre.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module smpre_rom.
Definition HASH : nat := 4302.
Definition pre_map_id : nat := 4310.
Definition pre_count_id : nat := 4311.

Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition pre_map_loc := rom_map_loc (smud_rom.hash_input T) (th_N T) pre_map_id.
Definition pre_count_loc := rom_count_loc pre_count_id.
Definition locations :=
  [fmap pre_pp_loc T; pre_tgts_loc T; pre_tws_loc T; pre_rev_loc;
    pre_map_loc; pre_count_loc].

Definition pre_read (x : smud_rom.hash_input T) : raw_code (th_N T) :=
  rom_read (smud_rom.hash_input T) (th_N T) pre_map_id (th_dN T) x.
Definition pre_charge : raw_code unit := rom_charge pre_count_id q.
Definition pre_get_pp : raw_code (th_PP T) :=
  ppo ← get (pre_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None => pp ← th_dPP T ;; #put (pre_pp_loc T) := Some pp ;; ret pp
  end.

#[export] Instance pre_read_valid (I : Interface) x : ValidCode locations I (pre_read x).
Proof. rewrite /pre_read /rom_read /locations /pre_map_loc; ssprove_valid. Qed.
#[export] Instance pre_seed_valid (I : Interface) : ValidCode locations I pre_get_pp.
Proof. rewrite /pre_get_pp /locations; ssprove_valid. Qed.
#[export] Instance pre_charge_valid (I : Interface) : ValidCode locations I pre_charge.
Proof. rewrite /pre_charge /rom_charge /locations /pre_count_loc; ssprove_valid. Qed.

Definition I_SMPRE_rom := [interface
  [ PQUERY ] : { th_T T ~> th_N T };
  [ PGETPP ] : { 'unit ~> th_PP T };
  [ PCHECK ] : { 'nat × th_M T ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { smud_rom.hash_input T ~> th_N T }
].

(* Explicit validity keeps typeclass search bounded through the five
   oracles and the dependent target-lookup branches. *)
Definition SMPRE_rom (b : bool) : game I_SMPRE_rom.
Proof.
notypeclasses refine [package locations;
  [ PQUERY ] : { th_T T ~> th_N T } (t) {
    #assert (C t) ;;
    revealed ← get pre_rev_loc ;;
    #assert ~~ revealed ;;
    tws ← get (pre_tws_loc T) ;;
    #assert (size tws < p)%nat ;;
    #assert (t \notin tws) ;;
    x ← th_dM T ;;
    tgts ← get (pre_tgts_loc T) ;;
    #put (pre_tgts_loc T) := setm tgts (size tws) (t, x) ;;
    #put (pre_tws_loc T) := rcons tws t ;;
    pp ← pre_get_pp ;;
    pre_read ((pp, t), x)
  };
  [ PGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← pre_get_pp ;;
    #put pre_rev_loc := true ;;
    ret pp
  };
  [ PCHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
    revealed ← get pre_rev_loc ;;
    #assert revealed ;;
    tgts ← get (pre_tgts_loc T) ;;
    match getm tgts j with
    | Some (t0, x0) =>
        pp ← pre_get_pp ;;
        pre_charge ;;
        y ← pre_read ((pp, t0), m) ;;
        y0 ← pre_read ((pp, t0), x0) ;;
        ret (if b then y == y0 else false)
    | None => ret false
    end
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ C t ;;
    pp ← pre_get_pp ;;
    pre_read ((pp, t), m)
  };
  [ HASH ] : { smud_rom.hash_input T ~> th_N T } (x) {
    pre_charge ;; pre_read x
  }
].
ssprove_valid.
all: first [exact: pre_read_valid | exact: pre_seed_valid | exact: pre_charge_valid].
Defined.

End Game.
End smpre_rom.
