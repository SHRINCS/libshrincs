(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf

    Random-oracle PRF. Relative to [PRF_game], real evaluations read one
    lazy random-function table indexed by key and message. The additional
    HASH oracle reads that same table under an explicit key, charging [q].
    FQUERY retains its distinct-message rule and cap [p]. Its hidden key is
    also sampled in the ideal world, where it is unused. Private logs of
    returned values and HASH keys support the coupling and expose no new
    oracle. Every aborting check precedes the game bit. *)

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
Definition plants_loc := mkloc 4103 ([::] : chList (kh_M F × kh_N F)).
Definition queries_loc := mkloc 4104 ([::] : chList (kh_K F)).
Definition locations :=
  [fmap prf_k_loc F; prf_qs_loc F; map_loc; count_loc; plants_loc; queries_loc].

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

Definition query_body p (b : bool) (m : kh_M F) : raw_code (kh_N F) :=
  ms ← get (prf_qs_loc F) ;;
  #assert (size ms < p)%nat ;;
  #assert (m \notin ms) ;;
  #put (prf_qs_loc F) := rcons ms m ;;
  k ← get_key ;;
  y ← (if b then read_hash (k, m) else prog (kh_dN F)) ;;
  ps ← get plants_loc ;;
  #put plants_loc := (m, y) :: ps ;;
  ret y.

Definition hash_body q (x : hash_input) : raw_code (kh_N F) :=
  rom_charge 4101 q ;;
  qs ← get queries_loc ;;
  #put queries_loc := x.1 :: qs ;;
  read_hash x.

#[export] Instance query_body_valid (I : Interface) p b m :
  ValidCode locations I (query_body p b m).
Proof.
rewrite /query_body.
case: b; ssprove_valid.
- exact: get_key_valid.
- exact: read_hash_valid.
- exact: get_key_valid.
Qed.

#[export] Instance hash_body_valid (I : Interface) q x :
  ValidCode locations I (hash_body q x).
Proof.
rewrite /hash_body.
ssprove_valid.
- exact: charge_valid.
- exact: read_hash_valid.
Qed.

Definition I_PRF_rom := [interface
  [ FQUERY ] : { kh_M F ~> kh_N F };
  [ HASH ] : { hash_input ~> kh_N F }
].

Definition PRF_rom (p q : nat) (b : bool) : game I_PRF_rom.
Proof.
notypeclasses refine [package locations;
  [ FQUERY ] : { kh_M F ~> kh_N F } (m) { query_body p b m };
  [ HASH ] : { hash_input ~> kh_N F } (x) { hash_body q x }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: hash_body_valid |
  exact: get_key_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

Lemma query_resolve p q b m :
  resolve (PRF_rom p q b) (FQUERY, (kh_M F, kh_N F)) m = query_body p b m.
Proof. by rewrite /PRF_rom /resolve /= coerce_kleisliE. Qed.

Lemma hash_resolve p q b x :
  resolve (PRF_rom p q b) (HASH, (hash_input, kh_N F)) x = hash_body q x.
Proof. by rewrite /PRF_rom /resolve /= coerce_kleisliE. Qed.

End Game.
End prf_rom.
