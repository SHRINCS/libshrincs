(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.oracle

    A memoized random function and a separate query charge. Internal
    evaluations and free collection queries use the same table as charged
    adversary queries. Each game supplies its table and counter identifiers. *)

From Shrincs.internal.ssprove.lib Require Import prelude.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Oracle.
Context (X Y : choice_type) (id : nat) (dY : dist Y).

Definition rom_map_loc := mkloc id (emptym : chMap X Y).

Definition rom_read (x : X) : raw_code Y :=
  table ← get rom_map_loc ;;
  match getm table x with
  | Some y => ret y
  | None =>
      y ← dY ;;
      #put rom_map_loc := setm table x y ;;
      ret y
  end.

#[export] Instance rom_read_valid (I : Interface) x :
  ValidCode [fmap rom_map_loc] I (rom_read x).
Proof.
rewrite /rom_read.
ssprove_valid.
Qed.

Lemma rom_read_present (x : X) (y : Y) (h : heap) :
  getm (get_heap h rom_map_loc) x = Some y ->
  Pr_code (rom_read x) h = Pr_code (ret y) h.
Proof.
move=> hx.
by rewrite /rom_read Pr_code_get hx.
Qed.

Lemma rom_read_missing (x : X) (h : heap) :
  getm (get_heap h rom_map_loc) x = None ->
  Pr_code (rom_read x) h =
  Pr_code (y ← dY ;;
    #put rom_map_loc := setm (get_heap h rom_map_loc) x y ;;
    ret y) h.
Proof.
move=> hx.
by rewrite /rom_read Pr_code_get hx.
Qed.

End Oracle.

Definition rom_count_loc (id : nat) := mkloc id (0 : nat).

(** Charge calls, including cache hits. Games invoke this before branching
    on their bit, so exhausting the budget aborts both branches alike. *)
Definition rom_charge (id q : nat) : raw_code 'unit :=
  count ← get (rom_count_loc id) ;;
  #assert (count < q)%nat ;;
  #put (rom_count_loc id) := count.+1 ;;
  ret tt.

#[export] Instance rom_charge_valid (I : Interface) id q :
  ValidCode [fmap rom_count_loc id] I (rom_charge id q).
Proof.
rewrite /rom_charge.
ssprove_valid.
Qed.
