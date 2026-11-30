(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_shadow

    Instrumentation for the SM-UD coupling. The query log contains only
    charged HASH inputs in the target class. Plant records retain the
    hidden input and returned output of each challenge. Neither record
    is visible to the adversary. Public game definitions are unchanged. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud.

Import PackageNotation smud smud_rom.
#[local] Open Scope package_scope.

Section Overlay.
Context (X Y : choice_type).

Definition plant_table (ps : seq (X × Y)) (m : chMap X Y) : chMap X Y :=
  foldr (fun p tab => setm tab p.1 p.2) m ps.

Lemma plant_table_nil m : plant_table [::] m = m.
Proof. by []. Qed.

Lemma plant_table_cons p ps m :
  plant_table (p :: ps) m = setm (plant_table ps m) p.1 p.2.
Proof. by []. Qed.

Lemma plant_table_get ps m x :
  x \notin [seq p.1 | p <- ps] -> getm (plant_table ps m) x = getm m x.
Proof.
elim: ps => [|[k v] ps ih] //=.
rewrite in_cons negb_or => /andP [hx hp].
rewrite setmE (negbTE hx).
exact: ih.
Qed.

Lemma plant_table_set ps m x y :
  x \notin [seq p.1 | p <- ps] ->
  plant_table ps (setm m x y) = setm (plant_table ps m) x y.
Proof.
elim: ps => [|[k v] ps ih] //=.
rewrite in_cons negb_or => /andP [hx hp].
rewrite (ih hp).
apply: setmC.
exact: hx.
Qed.

End Overlay.

Module smud_shadow.
Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition plant : choice_type := hash_input T × th_N T.
Definition plants_loc := mkloc 4003 ([::] : chList plant).
Definition queries_loc := mkloc 4004 ([::] : chList (th_T T × th_M T)).
Definition locations :=
  [fmap ud_pp_loc T; ud_tws_loc T; ud_rev_loc;
    map_loc T; count_loc; plants_loc; queries_loc].

#[local] Instance shadow_read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash T x).
Proof.
rewrite /read_hash /rom_read /locations /map_loc.
ssprove_valid.
Qed.

#[local] Instance shadow_get_pp_valid (I : Interface) :
  ValidCode locations I (get_pp T).
Proof.
rewrite /get_pp /locations.
ssprove_valid.
Qed.

#[local] Instance shadow_charge_valid (I : Interface) :
  ValidCode locations I (rom_charge 4001 q).
Proof.
rewrite /rom_charge /locations /count_loc.
ssprove_valid.
Qed.

Definition project_input (x : hash_input T) : th_T T × th_M T := (x.1.2, x.2).
Definition plant_input (p : plant) : th_T T × th_M T := project_input p.1.

Definition bad (h : heap) : bool :=
  has (fun x => x \in [seq plant_input p | p <- get_heap h plants_loc])
    (get_heap h queries_loc).

Definition overlay (h : heap) : heap :=
  set_heap h (map_loc T)
    (plant_table (hash_input T) (th_N T)
      (get_heap h plants_loc) (get_heap h (map_loc T))).

Definition query_body (b : bool) (t : th_T T) : raw_code (th_N T) :=
  #assert (C t) ;;
  revealed ← get ud_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (ud_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (t \notin tws) ;;
  #put (ud_tws_loc T) := rcons tws t ;;
  pp ← get_pp T ;;
  x ← th_dM T ;;
  y ← (if b then read_hash T ((pp, t), x) else prog (th_dN T)) ;;
  ps ← get plants_loc ;;
  #put plants_loc := (((pp, t), x), y) :: ps ;;
  ret y.

Lemma query_body_valid (I : Interface) b t : ValidCode locations I (query_body b t).
Proof.
rewrite /query_body.
case: b; ssprove_valid.
- exact: shadow_get_pp_valid.
- exact: shadow_read_hash_valid.
- exact: shadow_get_pp_valid.
Qed.

End Game.
End smud_shadow.
