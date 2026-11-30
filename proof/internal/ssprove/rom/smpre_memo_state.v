(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_memo_state

    The message and image representations of an SM-PRE target agree
    through the shared, monotone random-function table. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud smpre smpre_cached.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section MemoState.
Context (T : thf).

Definition memo_private := unionm (smpre_rom.locations T) (smpre_cached.locations T).

Definition memo_targets (ppo : option (th_PP T))
    (tab : chMap (smud_rom.hash_input T) (th_N T))
    (ms : chMap 'nat (th_T T × th_M T))
    (ys : chMap 'nat (th_T T × th_N T)) : Prop :=
  forall j, match getm ms j with
  | None => getm ys j = None
  | Some (t,x) => exists pp y,
      ppo = Some pp /\ getm ys j = Some (t,y) /\ getm tab ((pp,t),x) = Some y
  end.

Record memo_state (h0 h1 : heap) : Prop := {
  memo_outside : heap_ignore memo_private (h0,h1);
  memo_pp : get_heap h0 (smpre.pre_pp_loc T) = get_heap h1 (smud.ud_pp_loc T);
  memo_tws : get_heap h0 (smpre.pre_tws_loc T) = get_heap h1 (smud.ud_tws_loc T);
  memo_rev : get_heap h0 smpre.pre_rev_loc = get_heap h1 smud.ud_rev_loc;
  memo_count : get_heap h0 smpre_rom.pre_count_loc = get_heap h1 smud_rom.count_loc;
  memo_map : get_heap h0 (smpre_rom.pre_map_loc T) = get_heap h1 (smud_rom.map_loc T);
  memo_tgts : memo_targets (get_heap h0 (smpre.pre_pp_loc T))
    (get_heap h0 (smpre_rom.pre_map_loc T))
    (get_heap h0 (smpre.pre_tgts_loc T)) (get_heap h1 (smpre_cached.targets_loc T))
}.
Definition memo_inv : precond := fun '(h0,h1) => memo_state h0 h1.

Lemma memo_empty : memo_state empty_heap empty_heap.
Proof.
by constructor.
Qed.

Lemma memo_INV : INV' (smpre_rom.locations T) (smpre_cached.locations T) memo_inv.
Proof.
move=> h0 h1; split.
- move=> hi l n0 n1; apply: (memo_outside _ _ hi).
  by rewrite /memo_private domm_union in_fsetU negb_or n0 n1.
- move=> hi l v n0 n1.
  have hn : l.1 \notin domm memo_private
    by rewrite /memo_private domm_union in_fsetU negb_or n0 n1.
  have hneq (l' : Location) : fhas memo_private l' -> l'.1 != l.1.
  { move=> hl; apply/negP => /eqP he.
    by move: hn; rewrite -he (fhas_in _ _ hl). }
  case: hi => hi hp ht hr hc hm hg.
  constructor.
  + exact: (put_pre_cond_heap_ignore l v memo_private h0 h1 hi).
  all: rewrite !get_set_heap_neq; try assumption;
    apply: hneq; rewrite /memo_private /smpre_rom.locations /smpre_cached.locations; fmap_solve.
Qed.

Lemma memo_targets_seed ppo tab ms ys pp :
  memo_targets ppo tab ms ys ->
  (ppo = None \/ ppo = Some pp) -> memo_targets (Some pp) tab ms ys.
Proof.
move=> hg hp j; have hj := hg j.
case: (getm ms j) => [[t x]|] in hj * => //.
case: hj => pp' [y [he [hy hm]]].
case: hp => hp; first by rewrite hp in he.
have e : pp' = pp by congruence.
subst pp'.
by exists pp, y.
Qed.

Lemma memo_targets_extend ppo tab tab' ms ys :
  memo_targets ppo tab ms ys ->
  (forall z y, getm tab z = Some y -> getm tab' z = Some y) ->
  memo_targets ppo tab' ms ys.
Proof.
move=> hg he j; have hj := hg j.
case: (getm ms j) => [[t x]|] in hj * => //.
case: hj => pp [y [hp [hy hm]]].
exists pp, y; repeat split => //; exact: he.
Qed.

Lemma memo_targets_insert ppo tab ms ys j t x pp y :
  memo_targets ppo tab ms ys -> ppo = Some pp ->
  getm tab ((pp,t),x) = Some y ->
  memo_targets ppo tab (setm ms j (t,x)) (setm ys j (t,y)).
Proof.
move=> hg hp hm k; rewrite /memo_targets !setmE.
case: (k == j); last exact: hg.
by exists pp, y.
Qed.

Ltac memo_gets := rewrite ?get_set_heap_eq ?get_set_heap_neq //.
Ltac memo_private_put :=
  first [apply: heap_ignore_set_l | apply: heap_ignore_set_r];
  [apply: fhas_in; rewrite /memo_private /smpre_rom.locations /smpre_cached.locations; fmap_solve|].

Lemma memo_set_seed h0 h1 pp : memo_state h0 h1 ->
  (get_heap h0 (smpre.pre_pp_loc T) = None \/ get_heap h0 (smpre.pre_pp_loc T) = Some pp) ->
  memo_state (set_heap h0 (smpre.pre_pp_loc T) (Some pp))
    (set_heap h1 (smud.ud_pp_loc T) (Some pp)).
Proof.
move=> hi hp; case: hi => ho hpp ht hr hc hm hg.
constructor.
- do 2 memo_private_put; exact: ho.
- by rewrite !get_set_heap_eq.
- by memo_gets.
- by memo_gets.
- by memo_gets.
- by memo_gets.
- memo_gets; exact: memo_targets_seed hg hp.
Qed.

Lemma memo_set_rev h0 h1 v : memo_state h0 h1 ->
  memo_state (set_heap h0 smpre.pre_rev_loc v) (set_heap h1 smud.ud_rev_loc v).
Proof.
case=> ho hp ht hr hc hm hg; constructor.
- do 2 memo_private_put; exact: ho.
all: by memo_gets.
Qed.

Lemma memo_set_count h0 h1 v : memo_state h0 h1 ->
  memo_state (set_heap h0 smpre_rom.pre_count_loc v)
    (set_heap h1 smud_rom.count_loc v).
Proof.
case=> ho hp ht hr hc hm hg; constructor.
- do 2 memo_private_put; exact: ho.
all: by memo_gets.
Qed.

Lemma memo_set_table h0 h1 tab : memo_state h0 h1 ->
  (forall z y, getm (get_heap h0 (smpre_rom.pre_map_loc T)) z = Some y ->
    getm tab z = Some y) ->
  memo_state (set_heap h0 (smpre_rom.pre_map_loc T) tab)
    (set_heap h1 (smud_rom.map_loc T) tab).
Proof.
move=> hi he; case: hi => ho hp ht hr hc hm hg; constructor.
- do 2 memo_private_put; exact: ho.
- by memo_gets.
- by memo_gets.
- by memo_gets.
- by memo_gets.
- by rewrite !get_set_heap_eq.
- memo_gets; exact: memo_targets_extend hg he.
Qed.

Lemma memo_set_target h0 h1 j t x pp y : memo_state h0 h1 ->
  get_heap h0 (smpre.pre_pp_loc T) = Some pp ->
  getm (get_heap h0 (smpre_rom.pre_map_loc T)) ((pp,t),x) = Some y ->
  memo_state
    (set_heap h0 (smpre.pre_tgts_loc T)
      (setm (get_heap h0 (smpre.pre_tgts_loc T)) j (t,x)))
    (set_heap h1 (smpre_cached.targets_loc T)
      (setm (get_heap h1 (smpre_cached.targets_loc T)) j (t,y))).
Proof.
move=> hi hp he; case: hi => ho hpp ht hr hc hm hg; constructor.
- do 2 memo_private_put; exact: ho.
- by memo_gets.
- by memo_gets.
- by memo_gets.
- by memo_gets.
- by memo_gets.
- memo_gets; exact: memo_targets_insert hg hp he.
Qed.

Lemma memo_set_tws h0 h1 ts : memo_state h0 h1 ->
  memo_state (set_heap h0 (smpre.pre_tws_loc T) ts)
    (set_heap h1 (smud.ud_tws_loc T) ts).
Proof.
case=> ho hp ht hr hc hm hg; constructor.
- do 2 memo_private_put; exact: ho.
all: by memo_gets.
Qed.

End MemoState.
