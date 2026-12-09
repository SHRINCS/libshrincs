(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_shadow

    Grinding reuses SM-TCR's implicit seed row, splice operation and
    sticky bad flag. Each reserved anchor owns one base-message slice,
    including failed searches. Only successful searches record a target.
    A decoder identifies at most one target for every paid candidate. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import grind smtcr_shadow.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module grind_shadow.

Section Game.
Context (T : thf) (Mb : choice_type).

Definition owners_loc := mkloc 4803 (emptym : chMap (th_T T) Mb).
Definition targets_loc := mkloc 4804 (emptym : chMap (th_T T) (Mb × th_N T)).
Definition locations := [fmap tcr_pp_loc T;
  stcrp_option.stcr_option_tgts_loc T Mb; tcr_tws_loc T; tcr_rev_loc;
  map_loc T; count_loc; row_loc T; seeds_loc T; hit_loc;
  owners_loc; targets_loc].

Context (decode : row_input T -> option (th_T T * Mb)).

Definition collision (ppo : option (th_PP T))
    (targets : chMap (th_T T) (Mb × th_N T))
    (x : hash_input T) (y : th_N T) : bool :=
  match ppo, decode (x.1.2, x.2) with
  | Some pp, Some (a, m) =>
      match getm targets a with
      | Some (m0, y0) => (x.1.1 == pp) && (m != m0) && (y == y0)
      | None => false
      end
  | _, _ => false
  end.

Definition mark (x : hash_input T) (y : th_N T) : raw_code 'unit :=
  ppo ← get (tcr_pp_loc T) ;;
  targets ← get targets_loc ;;
  hit ← get hit_loc ;;
  #put hit_loc := (hit || collision ppo targets x y)%bool ;;
  ret tt.

Context (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat).

Definition search (real : bool) t m cs :=
  grind_scan.search T C Mb enc prp (read_row T real) t m cs.

Definition query_body (real : bool) (t : th_T T) (m : Mb) :
    raw_code (option (th_N T * nat)) :=
  #assert (C t) ;;
  revealed ← get tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (anchor t \notin tws) ;;
  #put (tcr_tws_loc T) := rcons tws (anchor t) ;;
  owners ← get owners_loc ;;
  #put owners_loc := setm owners (anchor t) m ;;
  (if real then pp ← get_pp T ;; ret tt else ret tt) ;;
  found ← search real t m (iota 0 cap) ;;
  match found with
  | Some (y, i) =>
      tgts ← get (stcrp_option.stcr_option_tgts_loc T Mb) ;;
      #put (stcrp_option.stcr_option_tgts_loc T Mb) :=
        setm tgts (size tws) (t, (m, i)) ;;
      targets ← get targets_loc ;;
      #put targets_loc := setm targets (anchor t) (m, y) ;;
      ret (Some (y, i))
  | None => ret None
  end.

Definition check_body (b : bool) j (m : Mb) ctr : raw_code 'bool :=
  revealed ← get tcr_rev_loc ;;
  #assert revealed ;;
  pp ← getSome (tcr_pp_loc T) ;;
  tgts ← get (stcrp_option.stcr_option_tgts_loc T Mb) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, (m0, i0)) =>
      let target := enc t0 m0 i0 in
      let candidate := enc t0 m ctr in
      if C target.1 && C candidate.1 && (m != m0) then
        rom_charge 4101 q ;;
        y ← read_hash T ((pp, candidate.1), candidate.2) ;;
        mark ((pp, candidate.1), candidate.2) y ;;
        y0 ← read_hash T ((pp, target.1), target.2) ;;
        ret (if b then y == y0 else false)
      else ret false
  end.

Definition hash_body (x : hash_input T) : raw_code (th_N T) :=
  rom_charge 4101 q ;;
  revealed ← get tcr_rev_loc ;;
  seeds ← get (seeds_loc T) ;;
  #put (seeds_loc T) := (if revealed then seeds else x.1.1 :: seeds) ;;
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

Lemma shadow_row_valid (I : Interface) real x :
  ValidCode locations I (read_row T real x).
Proof.
rewrite /read_row.
case: real; ssprove_valid.
- exact: shadow_seed_valid.
- exact: shadow_read_valid.
Qed.

Lemma mark_valid (I : Interface) x y : ValidCode locations I (mark x y).
Proof. rewrite /mark /locations; ssprove_valid. Qed.

Lemma shadow_flush_valid (I : Interface) real pp :
  ValidCode locations I (flush T real pp).
Proof. rewrite /flush; case: real; rewrite /locations; ssprove_valid. Qed.

Lemma search_valid (I : Interface) real t m cs :
  ValidCode locations I (search real t m cs).
Proof. apply: grind_scan.search_valid => x; exact: shadow_row_valid. Qed.

Lemma query_body_valid (I : Interface) real t m :
  ValidCode locations I (query_body real t m).
Proof.
rewrite /query_body.
ssprove_valid.
all: first [exact: search_valid | exact: shadow_seed_valid].
Qed.

Lemma check_body_valid (I : Interface) b j m ctr :
  ValidCode locations I (check_body b j m ctr).
Proof.
rewrite /check_body.
ssprove_valid.
all: first [exact: shadow_read_valid | exact: shadow_charge_valid | exact: mark_valid].
Qed.

Lemma hash_body_valid (I : Interface) x : ValidCode locations I (hash_body x).
Proof.
rewrite /hash_body.
ssprove_valid.
all: first [exact: shadow_read_valid | exact: shadow_charge_valid | exact: mark_valid].
Qed.

Definition shadow_game (real b : bool) :
    game (stcrp_option_rom.I_STCRP_option_rom T Mb).
Proof.
notypeclasses refine [package locations;
  [ stcrp_option.SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } '(t, m) {
    query_body real t m
  };
  [ stcrp_option.SGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp T ;;
    flush T real pp ;;
    #put tcr_rev_loc := true ;;
    ret pp
  };
  [ stcrp_option.SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
    check_body b j m ctr
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ C t ;;
    revealed ← get tcr_rev_loc ;;
    if revealed then
      pp ← get_pp T ;;
      read_hash T ((pp, t), m)
    else read_row T real (t, m)
  };
  [ stcrp_option_rom.HASH ] : { hash_input T ~> th_N T } (x) {
    hash_body x
  }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: check_body_valid |
  exact: hash_body_valid | exact: shadow_seed_valid | exact: shadow_flush_valid |
  exact: shadow_read_valid | exact: shadow_row_valid].
Defined.

End Game.
End grind_shadow.
