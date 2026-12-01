(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr

    Classical random-oracle DSPR follows DSPR_game's reservation, reveal,
    and single terminal-check protocol. DQUERY, free outside-class EVAL,
    and HASH share one lazy table. HASH and an evaluating DCHECK share
    the enforced budget q; DCHECK charges once before the game bit.

    Second preimages concern the whole function. The terminal check fills
    every missing input of the selected finite node slice, retaining every
    previously assigned value, before applying the concrete game's finite
    second-preimage predicate. This completion is internal to one DCHECK. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.fill_avoid.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.
From mathcomp Require Import reals.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module dspr_rom.
Definition map_id : nat := 4400.
Definition count_id : nat := 4401.
Definition HASH : nat := 4402.

Section Game.
Context (T : thf) (encode : dspr.node -> th_M T)
  (C : th_T T -> bool) (p q : nat).

Definition hash_input := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := unionm (dspr.locations T) [fmap map_loc; count_loc].
Definition read_hash := rom_read hash_input (th_N T) map_id (th_dN T).
Definition charge := rom_charge count_id q.

Definition slice_keys (pp : th_PP T) (t : th_T T) : {fset hash_input} :=
  fset [seq ((pp,t),encode z) | z <- enum dspr.finite_node].
Definition missing_keys pp t (tab : chMap hash_input (th_N T)) :=
  [seq z <- slice_keys pp t | z \notin domm tab].
Definition complete_slice pp t : raw_code 'unit :=
  tab ← get map_loc ;;
  tab' ← fill_code (th_dN T) (missing_keys pp t tab) tab ;;
  #put map_loc := tab' ;;
  ret tt.
Definition table_second_preimage (tab : chMap hash_input (th_N T)) pp t (x : dspr.node) :=
  @dspr.second_preimage dspr.finite_node _
    (fun z => getm tab ((pp,t),encode z)) x.
Definition has_second_preimage pp t x : raw_code 'bool :=
  complete_slice pp t ;;
  tab ← get map_loc ;;
  ret (table_second_preimage tab pp t x).

#[export] Instance read_hash_valid (I : Interface) x : ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.
#[export] Instance seed_valid (I : Interface) : ValidCode locations I (dspr.get_pp T).
Proof. rewrite /dspr.get_pp /locations /dspr.locations; ssprove_valid. Qed.
#[export] Instance charge_valid (I : Interface) : ValidCode locations I charge.
Proof. rewrite /charge /rom_charge /locations /count_loc; ssprove_valid. Qed.
#[export] Instance complete_valid (I : Interface) pp t :
  ValidCode locations I (complete_slice pp t).
Proof.
rewrite /complete_slice /locations; ssprove_valid.
exact: fill_code_valid.
Qed.
#[export] Instance second_preimage_valid (I : Interface) pp t x :
  ValidCode locations I (has_second_preimage pp t x).
Proof.
rewrite /has_second_preimage.
eapply valid_bind; first exact: complete_valid.
move=> []; rewrite /locations; ssprove_valid.
Qed.

Definition check_body (b : bool) (candidate : nat * bool) : raw_code 'bool :=
  done ← get dspr.done_loc ;; #assert ~~ done ;;
  revealed ← get dspr.revealed_loc ;; #assert revealed ;;
  pp ← getSome (dspr.pp_loc T) ;;
  targets ← get (dspr.targets_loc T) ;;
  #put dspr.done_loc := true ;;
  match getm targets candidate.1 with
  | None => ret false
  | Some (t,x) =>
      charge ;;
      sp ← has_second_preimage pp t x ;;
      ret (if b then sp == candidate.2 else sp)
  end.

#[export] Instance check_valid (I : Interface) b candidate :
  ValidCode locations I (check_body b candidate).
Proof.
rewrite /check_body /locations /dspr.locations; ssprove_valid.
all: first [exact: charge_valid | exact: second_preimage_valid].
Qed.

Definition I_DSPR_prefix := [interface
  [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T };
  [ dspr.DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].
Definition I_DSPR := [interface
  [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T };
  [ dspr.DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T };
  [ dspr.DCHECK ] : { 'nat × 'bool ~> 'bool }
].

Definition DSPR_rom (b : bool) : game I_DSPR.
Proof.
notypeclasses refine [package locations;
  [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T } '(t,x) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    #assert C t ;;
    revealed ← get dspr.revealed_loc ;; #assert ~~ revealed ;;
    tweaks ← get (dspr.tweaks_loc T) ;;
    #assert (size tweaks < p)%nat ;; #assert t \notin tweaks ;;
    targets ← get (dspr.targets_loc T) ;;
    #put (dspr.targets_loc T) := setm targets (size tweaks) (t,x) ;;
    #put (dspr.tweaks_loc T) := rcons tweaks t ;;
    pp ← dspr.get_pp T ;;
    read_hash ((pp,t),encode x)
  };
  [ dspr.DGETPP ] : { 'unit ~> th_PP T } (_) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    pp ← dspr.get_pp T ;; #put dspr.revealed_loc := true ;; ret pp
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t,m) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    #assert ~~ C t ;;
    pp ← dspr.get_pp T ;; read_hash ((pp,t),m)
  };
  [ HASH ] : { hash_input ~> th_N T } (z) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    charge ;; read_hash z
  };
  [ dspr.DCHECK ] : { 'nat × 'bool ~> 'bool } (candidate) {
    check_body b candidate
  }
].
ssprove_valid.
all: first [exact: seed_valid | exact: read_hash_valid | exact: charge_valid | exact: check_valid | rewrite /locations /dspr.locations; fmap_solve].
Defined.

Definition measure (B : package I_DSPR_prefix dspr.candidate_export) : package I_DSPR A_export.
Proof.
notypeclasses refine [package (loc B);
  [ RUN.1 ] : { 'unit ~> 'bool } (_) {
    candidate ← resolve B (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt ;;
    opr (mkopsig dspr.DCHECK ('nat × 'bool) 'bool) candidate (fun b => ret b)
  }
].
ssprove_valid.
eapply valid_injectMap; last eapply valid_resolve; try exact: pack_valid.
- rewrite /I_DSPR /I_DSPR_prefix; fmap_solve.
- by fmap_solve.
Defined.

End Game.

Definition AdvOf {T : thf} (G : bool -> nom_package)
    (B : package (I_DSPR_prefix T) dspr.candidate_export) : Axioms.R :=
  dspr.success_gap G (measure T B).

End dspr_rom.
