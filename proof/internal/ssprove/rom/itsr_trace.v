(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_trace

    Proof-only origins for the lazy ITSR table. A challenge reserves V_j
    without sampling its value. Fresh charged reads reserve U_i. The slot
    table records full outputs, and first pulls record challenge indices. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle itsr.

Import PackageNotation games.itsr itsr_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module itsr_trace.

Definition slot : choice_type := 'bool × 'nat.
Definition direct_slot (i : nat) : slot := (false, i).
Definition challenge_slot (j : nat) : slot := (true, j).

Section Trace.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Definition origins_loc := mkloc 4510 (emptym : chMap (hash_input F) slot).
Definition tape_loc := mkloc 4511 (emptym : chMap slot (kh_N F)).
Definition pulls_loc := mkloc 4512 (emptym : chMap 'nat 'nat).
Definition candidate_loc := mkloc 4513 (None : option (hash_input F)).
Definition won_loc := mkloc 4514 false.
Definition ghost_locations :=
  [fmap origins_loc; tape_loc; pulls_loc; candidate_loc; won_loc].
Definition locations := unionm (itsr_rom.locations F) ghost_locations.

Definition register (s : slot) (x : hash_input F) : raw_code slot :=
  origins ← get origins_loc ;;
  match getm origins x with
  | Some old => ret old
  | None => #put origins_loc := setm origins x s ;; ret s
  end.

Definition record_pull (j : nat) (s : slot) : raw_code 'unit :=
  if s.1 then ret tt else
    pulls ← get pulls_loc ;;
    match getm pulls s.2 with
    | Some _ => ret tt
    | None => #put pulls_loc := setm pulls s.2 j ;; ret tt
    end.

Definition read_value (frozen : bool) (s : slot) (x : hash_input F) :
    raw_code (kh_N F) :=
  table ← get (map_loc F) ;;
  match getm table x with
  | Some y => ret y
  | None =>
      y ← (if frozen then
        tape ← get tape_loc ;;
        #assert (isSome (getm tape s)) as present ;;
        ret (getSome (getm tape s) present)
        else kh_dN F) ;;
      tape ← get tape_loc ;;
      #put tape_loc := setm tape s y ;;
      #put (map_loc F) := setm table x y ;;
      ret y
  end.

Definition read_hash (frozen : bool) (s : slot) (x : hash_input F) :
    raw_code (kh_N F) :=
  old ← register s x ;;
  read_value frozen old x.

Fixpoint read_entries (frozen : bool) (log : seq (hash_input F)) :
    raw_code {fset E} :=
  match log with
  | [::] => ret fset0
  | x :: rest =>
      y ← read_hash frozen (challenge_slot 0) x ;;
      entries ← read_entries frozen rest ;;
      ret (parse x.2 y `|` entries)%fset
  end.

Lemma register_valid (I : Interface) s x : ValidCode locations I (register s x).
Proof. rewrite /register /locations /ghost_locations /itsr_rom.locations; ssprove_valid. Qed.

Lemma record_pull_valid (I : Interface) j s :
  ValidCode locations I (record_pull j s).
Proof. rewrite /record_pull /locations /ghost_locations /itsr_rom.locations; ssprove_valid. Qed.

Lemma read_value_valid (I : Interface) frozen s x :
  ValidCode locations I (read_value frozen s x).
Proof.
rewrite /read_value /locations /ghost_locations /itsr_rom.locations.
ssprove_valid.
Qed.

Lemma read_hash_valid (I : Interface) frozen s x :
  ValidCode locations I (read_hash frozen s x).
Proof.
apply: valid_bind; first exact: register_valid.
move=> old; exact: read_value_valid.
Qed.

Lemma read_entries_valid (I : Interface) frozen log :
  ValidCode locations I (read_entries frozen log).
Proof.
elim: log => [|x log ih]; cbn [read_entries]; first exact: valid_ret.
apply: valid_bind; first exact: read_hash_valid.
move=> y; apply: (valid_bind _ _ _ _ (read_entries frozen log)).
by move=> entries; apply: valid_ret.
Qed.

Lemma charge_valid (I : Interface) q :
  ValidCode locations I (rom_charge count_id q).
Proof.
rewrite /rom_charge /locations /ghost_locations /itsr_rom.locations /count_loc.
ssprove_valid.
Qed.

Definition trace_game (frozen : bool) (p q : nat) (b : bool) : game (I_ITSR_rom F).
Proof.
notypeclasses refine [package locations;
  [ IQUERY ] : { kh_M F ~> kh_K F } (m) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    count ← get itsr_count_loc ;;
    #assert (count < p)%nat ;;
    #put itsr_count_loc := count.+1 ;;
    k ← kh_dK F ;;
    origin ← register (challenge_slot count) (k, m) ;;
    record_pull count origin ;;
    log ← get (itsr_log_loc F) ;;
    #put (itsr_log_loc F) := rcons log (k, m) ;;
    ret k
  };
  [ ICHECK ] : { hash_input F ~> 'bool } (candidate) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    #put itsr_done_loc := true ;;
    #put candidate_loc := Some candidate ;;
    log ← get (itsr_log_loc F) ;;
    count ← get count_loc ;;
    rom_charge count_id q ;;
    y ← read_hash frozen (direct_slot count) candidate ;;
    entries ← read_entries frozen log ;;
    let won := (candidate \notin log) && fsubset (parse candidate.2 y) entries in
    #put won_loc := won ;;
    ret (b && won)
  };
  [ HASH ] : { hash_input F ~> kh_N F } (x) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    count ← get count_loc ;;
    rom_charge count_id q ;;
    read_hash frozen (direct_slot count) x
  }
].
ssprove_valid.
all: first [exact: register_valid | exact: record_pull_valid |
  exact: read_hash_valid | exact: read_entries_valid | exact: charge_valid].
Defined.

End Trace.
End itsr_trace.
