(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr

    Random-oracle ITSR, with the concrete game's key-only IQUERY, cap p,
    terminal ICHECK and subset-coverage win test. A pure parser consumes
    each shared lazy-table output. HASH exposes the full output at (key,
    message); it and ICHECK share one budget q. ICHECK charges its candidate
    read, including cache hits, before the bit. Reads of the logged pairs
    are internal and uncharged. All three oracles refuse after ICHECK;
    all reads, sampling, guards and flag updates precede the game bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.

Import PackageNotation itsr.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module itsr_rom.

Definition HASH : nat := 4502.
Definition map_id : nat := 4500.
Definition count_id : nat := 4501.

Section Game.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E})
  (p q : nat).

Definition hash_input : choice_type := kh_K F × kh_M F.
Definition map_loc := rom_map_loc hash_input (kh_N F) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap itsr_log_loc F; itsr_count_loc;
  itsr_done_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (kh_N F) :=
  rom_read hash_input (kh_N F) map_id (kh_dN F) x.

Fixpoint read_entries (log : seq hash_input) : raw_code {fset E} :=
  match log with
  | [::] => ret fset0
  | x :: rest =>
      y ← read_hash x ;;
      entries ← read_entries rest ;;
      ret (parse x.2 y `|` entries)%fset
  end.

Lemma read_hash_valid (I : Interface) x : ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma read_entries_valid (I : Interface) log :
  ValidCode locations I (read_entries log).
Proof.
elim: log => [|x log ih]; cbn [read_entries]; first exact: valid_ret.
apply: valid_bind; first exact: read_hash_valid.
move=> y; apply: (valid_bind _ _ _ _ (read_entries log)).
by move=> entries; apply: valid_ret.
Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_ITSR_rom := [interface
  [ IQUERY ] : { kh_M F ~> kh_K F };
  [ ICHECK ] : { hash_input ~> 'bool };
  [ HASH ] : { hash_input ~> kh_N F }
].

(* Explicit validity avoids searching through recursive log evaluation. *)
Definition ITSR_rom (b : bool) : game I_ITSR_rom.
Proof.
notypeclasses refine [package locations;
  [ IQUERY ] : { kh_M F ~> kh_K F } (m) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    count ← get itsr_count_loc ;;
    #assert (count < p)%nat ;;
    #put itsr_count_loc := count.+1 ;;
    k ← kh_dK F ;;
    log ← get (itsr_log_loc F) ;;
    #put (itsr_log_loc F) := rcons log (k, m) ;;
    ret k
  };
  [ ICHECK ] : { hash_input ~> 'bool } (candidate) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    #put itsr_done_loc := true ;;
    log ← get (itsr_log_loc F) ;;
    rom_charge count_id q ;;
    y ← read_hash candidate ;;
    entries ← read_entries log ;;
    ret (b && (candidate \notin log) && fsubset (parse candidate.2 y) entries)
  };
  [ HASH ] : { hash_input ~> kh_N F } (x) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    rom_charge count_id q ;;
    read_hash x
  }
].
ssprove_valid.
all: first [exact: read_hash_valid | exact: read_entries_valid | exact: charge_valid].
Defined.

End Game.
End itsr_rom.
