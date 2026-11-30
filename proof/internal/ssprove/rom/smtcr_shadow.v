(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_shadow

    Before revelation the shadow uses an implicit row independent of the
    public seed. GETPP splices that row into the public table. A seed hit
    before revelation or a candidate collision afterward marks bad.
    The real mode only records proof state around the original oracles. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smtcr smud_shadow.

Import PackageNotation smtcr smtcr_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module smtcr_shadow.

Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition row_input : choice_type := th_T T × th_M T.
Definition row_entry : choice_type := row_input × th_N T.
Definition row_loc := mkloc 4103 ([::] : chList row_entry).
Definition seeds_loc := mkloc 4104 ([::] : chList (th_PP T)).
Definition targets_loc := mkloc 4105 (emptym : chMap (th_T T) (th_M T × th_N T)).
Definition hit_loc := mkloc 4106 false.
Definition locations := [fmap tcr_pp_loc T; tcr_tgts_loc T; tcr_tws_loc T;
  tcr_rev_loc; map_loc T; count_loc; row_loc; seeds_loc; targets_loc; hit_loc].

Definition row_table (ps : seq row_entry) : chMap row_input (th_N T) :=
  plant_table row_input (th_N T) ps emptym.

Definition lift_entry (pp : th_PP T) (e : row_entry) : hash_input T × th_N T :=
  (((pp, e.1.1), e.1.2), e.2).

Definition splice (pp : th_PP T) (ps : seq row_entry)
    (tab : chMap (hash_input T) (th_N T)) :=
  plant_table (hash_input T) (th_N T) [seq lift_entry pp e | e <- ps] tab.

Definition overlay (h : heap) : heap :=
  remm (match get_heap h (tcr_pp_loc T) with
    | Some pp => set_heap h (map_loc T)
        (splice pp (get_heap h row_loc) (get_heap h (map_loc T)))
    | None => h
    end) row_loc.1.

Definition bad (h : heap) : bool :=
  get_heap h hit_loc ||
    if get_heap h (tcr_pp_loc T) is Some pp
    then pp \in get_heap h seeds_loc else false.

Definition read_row (real : bool) (x : row_input) : raw_code (th_N T) :=
  if real then
    pp ← get_pp T ;;
    read_hash T ((pp, x.1), x.2)
  else
    ps ← get row_loc ;;
    match getm (row_table ps) x with
    | Some y => ret y
    | None =>
        y ← th_dN T ;;
        #put row_loc := (x, y) :: ps ;;
        ret y
    end.

Definition collision (ppo : option (th_PP T))
    (targets : chMap (th_T T) (th_M T × th_N T))
    (x : hash_input T) (y : th_N T) : bool :=
  match ppo, getm targets x.1.2 with
  | Some pp, Some (m0, y0) =>
      (x.1.1 == pp) && (x.2 != m0) && (y == y0)
  | _, _ => false
  end.

Definition mark (x : hash_input T) (y : th_N T) : raw_code 'unit :=
  ppo ← get (tcr_pp_loc T) ;;
  targets ← get targets_loc ;;
  hit ← get hit_loc ;;
  #put hit_loc := (hit || collision ppo targets x y)%bool ;;
  ret tt.

Definition flush (real : bool) (pp : th_PP T) : raw_code 'unit :=
  if real then ret tt else
    ps ← get row_loc ;;
    tab ← get (map_loc T) ;;
    #put (map_loc T) := splice pp ps tab ;;
    #put row_loc := [::] ;;
    ret tt.

Definition query_body (real : bool) (t : th_T T) (m : th_M T) : raw_code (th_N T) :=
  #assert (C t) ;;
  revealed ← get tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (t \notin tws) ;;
  tgts ← get (tcr_tgts_loc T) ;;
  #put (tcr_tgts_loc T) := setm tgts (size tws) (t, m) ;;
  #put (tcr_tws_loc T) := rcons tws t ;;
  y ← read_row real (t, m) ;;
  targets ← get targets_loc ;;
  #put targets_loc := setm targets t (m, y) ;;
  ret y.

Definition check_body (b : bool) (j : nat) (m : th_M T) : raw_code 'bool :=
  revealed ← get tcr_rev_loc ;;
  #assert revealed ;;
  tgts ← get (tcr_tgts_loc T) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, m0) =>
      rom_charge 4101 q ;;
      pp ← get_pp T ;;
      y ← read_hash T ((pp, t0), m) ;;
      mark ((pp, t0), m) y ;;
      y0 ← read_hash T ((pp, t0), m0) ;;
      ret (if b then (m != m0) && (y == y0) else false)
  end.

Definition hash_body (x : hash_input T) : raw_code (th_N T) :=
  rom_charge 4101 q ;;
  revealed ← get tcr_rev_loc ;;
  seeds ← get seeds_loc ;;
  #put seeds_loc := (if revealed then seeds else x.1.1 :: seeds) ;;
  y ← read_hash T x ;;
  (if revealed then mark x y else ret tt) ;;
  ret y.

Lemma shadow_read_valid (I : Interface) x :
  ValidCode locations I (read_hash T x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma shadow_seed_valid (I : Interface) : ValidCode locations I (get_pp T).
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma shadow_charge_valid (I : Interface) :
  ValidCode locations I (rom_charge 4101 q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Lemma read_row_valid (I : Interface) real x :
  ValidCode locations I (read_row real x).
Proof.
rewrite /read_row.
case: real; ssprove_valid.
- exact: shadow_seed_valid.
- exact: shadow_read_valid.
Qed.

Lemma mark_valid (I : Interface) x y : ValidCode locations I (mark x y).
Proof. rewrite /mark /locations; ssprove_valid. Qed.

Lemma flush_valid (I : Interface) real pp :
  ValidCode locations I (flush real pp).
Proof. rewrite /flush; case: real; rewrite /locations; ssprove_valid. Qed.

Lemma query_body_valid (I : Interface) real t m :
  ValidCode locations I (query_body real t m).
Proof.
rewrite /query_body.
ssprove_valid.
exact: read_row_valid.
Qed.

Lemma check_body_valid (I : Interface) b j m :
  ValidCode locations I (check_body b j m).
Proof.
rewrite /check_body.
ssprove_valid.
all: first [exact: shadow_seed_valid | exact: shadow_read_valid |
  exact: shadow_charge_valid | exact: mark_valid].
Qed.

Lemma hash_body_valid (I : Interface) x : ValidCode locations I (hash_body x).
Proof.
rewrite /hash_body.
ssprove_valid.
all: first [exact: shadow_read_valid | exact: shadow_charge_valid | exact: mark_valid].
Qed.

Definition shadow_game (real b : bool) : game (I_SMTCR_rom T).
Proof.
notypeclasses refine [package locations;
  [ TQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    query_body real t m
  };
  [ GETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp T ;;
    flush real pp ;;
    #put tcr_rev_loc := true ;;
    ret pp
  };
  [ CHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
    check_body b j m
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ (C t) ;;
    revealed ← get tcr_rev_loc ;;
    if revealed then
      pp ← get_pp T ;;
      read_hash T ((pp, t), m)
    else read_row real (t, m)
  };
  [ HASH ] : { hash_input T ~> th_N T } (x) { hash_body x }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: check_body_valid |
  exact: shadow_seed_valid | exact: shadow_read_valid | exact: flush_valid |
  exact: read_row_valid | exact: hash_body_valid].
Defined.

End Game.
End smtcr_shadow.
