(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr

    Random-oracle SM-TCR. Target selection, distinct-tweak reservation,
    revelation and the different-message win test follow SMTCR_game.
    Every evaluation reads one shared lazy table. HASH and an evaluating
    CHECK share the enforced cap q; EVAL outside the whole class is free.
    CHECK charges once for its candidate; its recorded target is a cached
    read. Both reads and the charge precede the game bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.

Import PackageNotation smtcr.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module smtcr_rom.

Definition HASH : nat := 4102.

Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) 4100.
Definition count_id : nat := 4101.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap tcr_pp_loc T; tcr_tgts_loc T; tcr_tws_loc T;
  tcr_rev_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) 4100 (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (tcr_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (tcr_pp_loc T) := Some pp ;;
      ret pp
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) : ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_SMTCR_rom := [interface
  [ TQUERY ] : { th_T T × th_M T ~> th_N T };
  [ GETPP ] : { 'unit ~> th_PP T };
  [ CHECK ] : { 'nat × th_M T ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

Definition query_body (t : th_T T) (m : th_M T) : raw_code (th_N T) :=
  #assert (C t) ;;
  revealed ← get tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (t \notin tws) ;;
  tgts ← get (tcr_tgts_loc T) ;;
  #put (tcr_tgts_loc T) := setm tgts (size tws) (t, m) ;;
  #put (tcr_tws_loc T) := rcons tws t ;;
  pp ← get_pp ;;
  read_hash ((pp, t), m).

Definition check_body (b : bool) (j : nat) (m : th_M T) : raw_code 'bool :=
  revealed ← get tcr_rev_loc ;;
  #assert revealed ;;
  tgts ← get (tcr_tgts_loc T) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, m0) =>
      rom_charge count_id q ;;
      pp ← get_pp ;;
      y ← read_hash ((pp, t0), m) ;;
      y0 ← read_hash ((pp, t0), m0) ;;
      ret (if b then (m != m0) && (y == y0) else false)
  end.

Lemma query_body_valid (I : Interface) t m :
  ValidCode locations I (query_body t m).
Proof.
rewrite /query_body.
ssprove_valid.
- exact: get_pp_valid.
- exact: read_hash_valid.
Qed.

Lemma check_body_valid (I : Interface) b j m :
  ValidCode locations I (check_body b j m).
Proof.
rewrite /check_body.
ssprove_valid.
- exact: charge_valid.
- exact: get_pp_valid.
- exact: read_hash_valid.
- exact: read_hash_valid.
Qed.

(* The helper validity lemmas are deliberately not typeclass instances:
   eager package inference searches through the opaque lazy-table code.
   Refine the package first, then discharge validity explicitly below. *)
Definition SMTCR_rom (b : bool) : game I_SMTCR_rom.
Proof.
notypeclasses refine [package locations;
  [ TQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert (C t) ;;
    revealed ← get tcr_rev_loc ;;
    #assert ~~ revealed ;;
    tws ← get (tcr_tws_loc T) ;;
    #assert (size tws < p)%nat ;;
    #assert (t \notin tws) ;;
    tgts ← get (tcr_tgts_loc T) ;;
    #put (tcr_tgts_loc T) := setm tgts (size tws) (t, m) ;;
    #put (tcr_tws_loc T) := rcons tws t ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ GETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put tcr_rev_loc := true ;;
    ret pp
  };
  [ CHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
    revealed ← get tcr_rev_loc ;;
    #assert revealed ;;
    tgts ← get (tcr_tgts_loc T) ;;
    match getm tgts j with
    | None => ret false
    | Some (t0, m0) =>
        rom_charge count_id q ;;
        pp ← get_pp ;;
        y ← read_hash ((pp, t0), m) ;;
        y0 ← read_hash ((pp, t0), m0) ;;
        ret (if b then (m != m0) && (y == y0) else false)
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
all: first [exact: query_body_valid | exact: check_body_valid |
  exact: get_pp_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

Lemma query_resolve b t m :
  resolve (SMTCR_rom b) (TQUERY, (th_T T × th_M T, th_N T)) (t, m) =
  query_body t m.
Proof. by rewrite /SMTCR_rom /resolve /= coerce_kleisliE. Qed.

Lemma check_resolve b j m :
  resolve (SMTCR_rom b) (CHECK, ('nat × th_M T, 'bool)) (j, m) =
  check_body b j m.
Proof. by rewrite /SMTCR_rom /resolve /= coerce_kleisliE. Qed.

End Game.
End smtcr_rom.
