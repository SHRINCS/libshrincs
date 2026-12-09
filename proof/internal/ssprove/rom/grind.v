(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind

    The two bounded grinding experiments with a shared lazy random
    function. Internal search reads are free. HASH and evaluating SCHECK
    calls share q, including cache hits. All aborts precede the game bit.
    Failed searches remain explicit in the option experiment. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module grind_scan.

Section Search.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool).
Context (read : th_T T * th_M T -> raw_code (th_N T)).

Fixpoint search (t : th_T T) (m : Mb) (cs : seq nat) :
    raw_code (option (th_N T * nat)) :=
  match cs with
  | [::] => ret None
  | i :: rest =>
      let x := enc t m i in
      if C x.1 then
        y ← read x ;;
        if prp y then ret (Some (y, i)) else search t m rest
      else search t m rest
  end.

Lemma search_valid (L : Locations) (I : Interface)
    (hr : forall x, ValidCode L I (read x)) t m cs :
  ValidCode L I (search t m cs).
Proof.
elim: cs => [|i cs ih]; cbn [search]; first exact: valid_ret.
case: (C (enc t m i).1); last exact: ih.
apply: valid_bind.
move=> y; case: (prp y); [exact: valid_ret | exact: ih].
Qed.

End Search.
End grind_scan.

Module stcrp_option_rom.

Import stcrp_option.

Definition HASH : nat := 4802.
Definition map_id : nat := 4100.
Definition count_id : nat := 4101.

Section Game.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap smtcr.tcr_pp_loc T;
  stcr_option_tgts_loc T Mb; smtcr.tcr_tws_loc T; smtcr.tcr_rev_loc;
  map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) map_id (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (smtcr.tcr_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (smtcr.tcr_pp_loc T) := Some pp ;;
      ret pp
  end.

Definition search pp t m cs :=
  grind_scan.search T C Mb enc prp
    (fun x => read_hash ((pp, x.1), x.2)) t m cs.

Definition query_body (t : th_T T) (m : Mb) :
    raw_code (option (th_N T * nat)) :=
  #assert (C t) ;;
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (smtcr.tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (anchor t \notin tws) ;;
  #put (smtcr.tcr_tws_loc T) := rcons tws (anchor t) ;;
  pp ← get_pp ;;
  found ← search pp t m (iota 0 cap) ;;
  match found with
  | Some (y, i) =>
      tgts ← get (stcr_option_tgts_loc T Mb) ;;
      #put (stcr_option_tgts_loc T Mb) := setm tgts (size tws) (t, (m, i)) ;;
      ret (Some (y, i))
  | None => ret None
  end.

Definition check_body (b : bool) j (m : Mb) ctr : raw_code 'bool :=
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert revealed ;;
  pp ← getSome (smtcr.tcr_pp_loc T) ;;
  tgts ← get (stcr_option_tgts_loc T Mb) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, (m0, i0)) =>
      let target := enc t0 m0 i0 in
      let candidate := enc t0 m ctr in
      if C target.1 && C candidate.1 && (m != m0) then
        rom_charge count_id q ;;
        y ← read_hash ((pp, candidate.1), candidate.2) ;;
        y0 ← read_hash ((pp, target.1), target.2) ;;
        ret (if b then y == y0 else false)
      else ret false
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Lemma search_valid (I : Interface) pp t m cs :
  ValidCode locations I (search pp t m cs).
Proof.
apply: grind_scan.search_valid => x.
exact: read_hash_valid.
Qed.

Lemma query_body_valid (I : Interface) t m :
  ValidCode locations I (query_body t m).
Proof.
rewrite /query_body.
ssprove_valid.
- exact: get_pp_valid.
- exact: search_valid.
Qed.

Lemma check_body_valid (I : Interface) b j m ctr :
  ValidCode locations I (check_body b j m ctr).
Proof.
rewrite /check_body.
ssprove_valid.
all: first [exact: charge_valid | exact: read_hash_valid].
Qed.

Definition I_STCRP_option_rom := [interface
  [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) };
  [ SGETPP ] : { 'unit ~> th_PP T };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

(** The concrete option game's anchor reservation, cap and None outcome
    are unchanged. Only hash evaluation is replaced by the shared random
    table, with HASH added and evaluating SCHECK charged before the bit. *)
Definition STCRP_option_rom (b : bool) : game I_STCRP_option_rom.
Proof.
notypeclasses refine [package locations;
  [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } '(t, m) {
    query_body t m
  };
  [ SGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put smtcr.tcr_rev_loc := true ;;
    ret pp
  };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
    check_body b j m ctr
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

End Game.
End stcrp_option_rom.

Module stcrp_rom.

Import stcrp.

Definition HASH : nat := 4902.
Definition map_id : nat := 4100.
Definition count_id : nat := 4101.

Section Game.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap smtcr.tcr_pp_loc T;
  stcrp_option.stcr_option_tgts_loc T Mb; smtcr.tcr_tws_loc T; smtcr.tcr_rev_loc;
  map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) map_id (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (smtcr.tcr_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (smtcr.tcr_pp_loc T) := Some pp ;;
      ret pp
  end.

Definition search pp t m cs :=
  grind_scan.search T C Mb enc prp
    (fun x => read_hash ((pp, x.1), x.2)) t m cs.

Definition query_body (t : th_T T) (m : Mb) :
    raw_code (th_N T * nat) :=
  #assert (C t) ;;
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (smtcr.tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (t \notin tws) ;;
  pp ← get_pp ;;
  found ← search pp t m (iota 0 cap) ;;
  match found with
  | Some (y, i) =>
      tgts ← get (stcrp_option.stcr_option_tgts_loc T Mb) ;;
      #put (stcrp_option.stcr_option_tgts_loc T Mb) := setm tgts (size tws) (t, (m, i)) ;;
      #put (smtcr.tcr_tws_loc T) := rcons tws t ;;
      ret (y, i)
  | None =>
      #assert false ;;
      y ← read_hash ((pp, (enc t m 0).1), (enc t m 0).2) ;;
      ret (y, 0)
  end.

Definition check_body (b : bool) j (m : Mb) ctr : raw_code 'bool :=
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert revealed ;;
  tgts ← get (stcrp_option.stcr_option_tgts_loc T Mb) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, (m0, i0)) =>
      let target := enc t0 m0 i0 in
      let candidate := enc t0 m ctr in
      if C target.1 && C candidate.1 && (m != m0) then
        rom_charge count_id q ;;
        pp ← get_pp ;;
        y ← read_hash ((pp, candidate.1), candidate.2) ;;
        y0 ← read_hash ((pp, target.1), target.2) ;;
        ret (if b then y == y0 else false)
      else ret false
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Lemma search_valid (I : Interface) pp t m cs :
  ValidCode locations I (search pp t m cs).
Proof.
apply: grind_scan.search_valid => x.
exact: read_hash_valid.
Qed.

Lemma query_body_valid (I : Interface) t m :
  ValidCode locations I (query_body t m).
Proof.
rewrite /query_body.
ssprove_valid.
- exact: get_pp_valid.
- exact: search_valid.
- exact: read_hash_valid.
Qed.

Lemma check_body_valid (I : Interface) b j m ctr :
  ValidCode locations I (check_body b j m ctr).
Proof.
rewrite /check_body.
ssprove_valid.
all: first [exact: charge_valid | exact: get_pp_valid | exact: read_hash_valid].
Qed.

Definition I_STCRP_rom := [interface
  [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat };
  [ SGETPP ] : { 'unit ~> th_PP T };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool };
  [ HASH ] : { hash_input ~> th_N T }
].

(** The concrete raw-tweak game's reservation, cap and exhaustion abort
    are unchanged. HASH is added; SCHECK charges once after its pure
    structural test, before the bit. There is no EVAL oracle. The bound
    will require p <= 1: at p >= 2 distinct raw tweaks may encode the same
    anchor, admitting the returned-target birthday attack. *)
Definition STCRP_rom (b : bool) : game I_STCRP_rom.
Proof.
notypeclasses refine [package locations;
  [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat } '(t, m) {
    query_body t m
  };
  [ SGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put smtcr.tcr_rev_loc := true ;;
    ret pp
  };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
    check_body b j m ctr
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

End Game.
End stcrp_rom.
