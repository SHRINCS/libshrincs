(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_shadow

    Proof-side SM-PRE transcripts. SM-UD's hidden plants and query log
    support the hidden-input coupling. A class-output log and monotone
    image-hit flag account for both orders of target and hash sampling. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud smud_shadow smpre smpre_cached.

Import PackageNotation smud smpre smud_rom smud_shadow smpre_rom smpre_cached.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module smpre_shadow.
Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition outputs_loc := mkloc 4304 ([::] : chList (th_T T × th_N T)).
Definition image_loc := mkloc 4306 false.
Definition locations :=
  [fmap ud_pp_loc T; ud_tws_loc T; ud_rev_loc;
    map_loc T; count_loc; plants_loc T; queries_loc T;
    targets_loc T; outputs_loc; image_loc].

Definition image_hit (tgts : chMap 'nat (th_T T × th_N T)) t y :=
  has (fun j => getm tgts j == Some (t, y)) (domm tgts).

Definition mark (hit : bool) : raw_code unit :=
  old ← get image_loc ;;
  #put image_loc := (old || hit)%B ;;
  ret tt.

Definition query_body (targets_real : bool) (t : th_T T) : raw_code (th_N T) :=
  tws ← get (ud_tws_loc T) ;;
  y ← smud_shadow.query_body T C p targets_real t ;;
  tgts ← get (targets_loc T) ;;
  #put (targets_loc T) := setm tgts (size tws) (t, y) ;;
  outs ← get outputs_loc ;;
  mark ((t, y) \in outs) ;;
  ret y.

Definition record (x : hash_input T) (y : th_N T) : raw_code (th_N T) :=
  if C x.1.2 then
    outs ← get outputs_loc ;;
    #put outputs_loc := (x.1.2, y) :: outs ;;
    tgts ← get (targets_loc T) ;;
    mark (image_hit tgts x.1.2 y) ;;
    ret y
  else ret y.

Definition hash_body (x : hash_input T) : raw_code (th_N T) :=
  y ← smud_shadow.hash_body T C q x ;;
  record x y.

Definition check_body (b : bool) (j : nat) (m : th_M T) : raw_code bool :=
  revealed ← get ud_rev_loc ;;
  #assert revealed ;;
  tgts ← get (targets_loc T) ;;
  match getm tgts j with
  | Some (t, y0) =>
      pp ← get_pp T ;;
      y ← hash_body ((pp, t), m) ;;
      ret (if b then y == y0 else false)
  | None => ret false
  end.

#[local] Instance shadow_seed_valid (I : Interface) :
  ValidCode locations I (get_pp T).
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.
#[local] Instance shadow_read_valid (I : Interface) x :
  ValidCode locations I (read_hash T x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.
#[local] Instance shadow_charge_valid (I : Interface) :
  ValidCode locations I (rom_charge 4001 q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Lemma query_valid (I : Interface) b t : ValidCode locations I (query_body b t).
Proof.
rewrite /query_body /smud_shadow.query_body /mark.
case: b; ssprove_valid.
- exact: shadow_seed_valid.
- exact: shadow_read_valid.
- exact: shadow_seed_valid.
Qed.

Lemma hash_valid (I : Interface) x : ValidCode locations I (hash_body x).
Proof.
rewrite /hash_body /smud_shadow.hash_body /record /mark.
ssprove_valid.
- exact: shadow_charge_valid.
- exact: shadow_read_valid.
Qed.

Lemma check_valid (I : Interface) b j m : ValidCode locations I (check_body b j m).
Proof.
rewrite /check_body /hash_body /smud_shadow.hash_body /record /mark.
ssprove_valid.
- exact: shadow_seed_valid.
- exact: shadow_charge_valid.
- exact: shadow_read_valid.
Qed.

Definition smpre_shadow_game (targets_real b : bool) : game (I_SMPRE_rom T).
Proof.
notypeclasses refine [package locations;
  [ PQUERY ] : { th_T T ~> th_N T } (t) { query_body targets_real t };
  [ PGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp
  };
  [ PCHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) { check_body b j m };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)
  };
  [ smpre_rom.HASH ] : { hash_input T ~> th_N T } (x) { hash_body x }
].
ssprove_valid.
all: first [exact: query_valid | exact: check_valid | exact: hash_valid |
  exact: shadow_seed_valid | exact: shadow_read_valid].
Defined.

Lemma query_resolve a b t :
  resolve (smpre_shadow_game a b) (PQUERY, (th_T T, th_N T)) t = query_body a t.
Proof. by rewrite /smpre_shadow_game /resolve /= coerce_kleisliE. Qed.
Lemma check_resolve a b j m :
  resolve (smpre_shadow_game a b) (PCHECK, ('nat × th_M T, 'bool)) (j, m) = check_body b j m.
Proof. by rewrite /smpre_shadow_game /resolve /= coerce_kleisliE. Qed.
Lemma hash_resolve a b x :
  resolve (smpre_shadow_game a b) (smpre_rom.HASH, (hash_input T, th_N T)) x = hash_body x.
Proof. by rewrite /smpre_shadow_game /resolve /= coerce_kleisliE. Qed.

Definition bad (h : heap) := (smud_shadow.bad T h || get_heap h image_loc)%B.

End Game.
End smpre_shadow.
