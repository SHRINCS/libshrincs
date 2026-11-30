(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_shadow

    Proof-side PRF instrumentation. Hidden-row plants and charged HASH
    keys are private transcripts; erasure relates this game to PRF_rom. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle prf.

Import PackageNotation games.prf prf_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module prf_shadow.
Section Game.
Context (F : khf).

Definition plants_loc := mkloc 4103 ([::] : chList (kh_M F × kh_N F)).
Definition queries_loc := mkloc 4104 ([::] : chList (kh_K F)).
Definition locations :=
  [fmap prf_k_loc F; prf_qs_loc F; map_loc F; count_loc; plants_loc; queries_loc].

#[export] Instance shadow_read_valid (I : Interface) x :
  ValidCode locations I (read_hash F x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.
#[export] Instance shadow_key_valid (I : Interface) :
  ValidCode locations I (get_key F).
Proof. rewrite /get_key /locations; ssprove_valid. Qed.
#[export] Instance shadow_charge_valid (I : Interface) q :
  ValidCode locations I (rom_charge 4101 q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition query_body p (b : bool) (m : kh_M F) : raw_code (kh_N F) :=
  ms ← get (prf_qs_loc F) ;;
  #assert (size ms < p)%nat ;;
  #assert (m \notin ms) ;;
  #put (prf_qs_loc F) := rcons ms m ;;
  k ← get_key F ;;
  y ← (if b then read_hash F (k, m) else prog (kh_dN F)) ;;
  ps ← get plants_loc ;;
  #put plants_loc := (m, y) :: ps ;;
  ret y.

Definition hash_body q (x : hash_input F) : raw_code (kh_N F) :=
  rom_charge 4101 q ;;
  qs ← get queries_loc ;;
  #put queries_loc := x.1 :: qs ;;
  read_hash F x.

#[export] Instance query_body_valid (I : Interface) p b m :
  ValidCode locations I (query_body p b m).
Proof.
rewrite /query_body.
case: b; ssprove_valid.
- exact: shadow_key_valid.
- exact: shadow_read_valid.
- exact: shadow_key_valid.
Qed.

#[export] Instance hash_body_valid (I : Interface) q x :
  ValidCode locations I (hash_body q x).
Proof.
rewrite /hash_body.
ssprove_valid.
- exact: shadow_charge_valid.
- exact: shadow_read_valid.
Qed.

Definition prf_shadow_game (p q : nat) (b : bool) : game (I_PRF_rom F).
Proof.
notypeclasses refine [package locations;
  [ FQUERY ] : { kh_M F ~> kh_N F } (m) { query_body p b m };
  [ HASH ] : { hash_input F ~> kh_N F } (x) { hash_body q x }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: hash_body_valid |
  exact: shadow_key_valid | exact: shadow_read_valid | exact: shadow_charge_valid].
Defined.

Lemma shadow_query_resolve p q b m :
  resolve (prf_shadow_game p q b) (FQUERY, (kh_M F, kh_N F)) m = query_body p b m.
Proof. by rewrite /prf_shadow_game /resolve /= coerce_kleisliE. Qed.

Lemma shadow_hash_resolve p q b x :
  resolve (prf_shadow_game p q b) (HASH, (hash_input F, kh_N F)) x = hash_body q x.
Proof. by rewrite /prf_shadow_game /resolve /= coerce_kleisliE. Qed.

End Game.
End prf_shadow.
