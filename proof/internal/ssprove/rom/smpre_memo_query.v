(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_memo_query

    Independent draws and private writes commute in PQUERY. These
    identities place the bookkeeping after the shared table read for
    the message/image coupling. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud smpre smpre_cached.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Query.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition memo_query0 t : raw_code (th_N T) :=
  #assert C t ;;
  rev ← get smpre.pre_rev_loc ;; #assert ~~ rev ;;
  tws ← get (smpre.pre_tws_loc T) ;;
  #assert (size tws < p)%nat ;; #assert (t \notin tws) ;;
  pp ← smpre_rom.pre_get_pp T ;;
  x ← th_dM T ;;
  y ← smpre_rom.pre_read T ((pp,t),x) ;;
  tgts ← get (smpre.pre_tgts_loc T) ;;
  #put (smpre.pre_tgts_loc T) := setm tgts (size tws) (t,x) ;;
  #put (smpre.pre_tws_loc T) := rcons tws t ;;
  ret y.

Definition memo_query1 t : raw_code (th_N T) :=
  #assert C t ;;
  rev ← get smud.ud_rev_loc ;; #assert ~~ rev ;;
  tws ← get (smud.ud_tws_loc T) ;;
  #assert (size tws < p)%nat ;; #assert (t \notin tws) ;;
  pp ← smud_rom.get_pp T ;;
  x ← th_dM T ;;
  y ← smud_rom.read_hash T ((pp,t),x) ;;
  tgts ← get (smpre_cached.targets_loc T) ;;
  #put (smpre_cached.targets_loc T) := setm tgts (size tws) (t,y) ;;
  #put (smud.ud_tws_loc T) := rcons tws t ;;
  ret y.

Lemma memo_query0_run b t h :
  Pr_code (resolve (smpre_rom.SMPRE_rom T C p q b)
    (smpre.PQUERY,(th_T T,th_N T)) t) h = Pr_code (memo_query0 t) h.
Proof.
rewrite /smpre_rom.SMPRE_rom /resolve /= coerce_kleisliE /memo_query0.
case: (C t) => //=.
rewrite !Pr_code_get.
case: (~~ get_heap h smpre.pre_rev_loc) => //=.
rewrite !Pr_code_get.
case: (size (get_heap h (smpre.pre_tws_loc T)) < p)%nat => //=.
case: (t \notin get_heap h (smpre.pre_tws_loc T)) => //=.
rewrite /smpre_rom.pre_get_pp.
repeat setoid_rewrite bind_assoc.
cbn [bind].
rewrite [RHS]Pr_code_get.
case hp: (get_heap h (smpre.pre_pp_loc T)) => [pp|].
- cbn [bind].
  rewrite !(Pr_code_fst (prog_valid (th_dM T))).
  apply: eq_dlet => x.
  rewrite !Pr_code_get !Pr_code_put !Pr_code_get !get_set_heap_neq // hp.
  cbn [bind].
  rewrite /smpre_rom.pre_read /rom_read.
  cbn [bind].
  rewrite !Pr_code_get !get_set_heap_neq //.
  case hz: (getm _ _) => [y|].
  + cbn [bind].
    by rewrite !Pr_code_get !Pr_code_put !Pr_code_ret.
  + cbn [bind].
    rewrite !(Pr_code_fst (prog_valid (th_dN T))).
    rewrite bind_assoc (Pr_code_fst (prog_valid (th_dN T))).
    apply: eq_dlet => y.
    cbn [bind].
    rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq // !Pr_code_put !Pr_code_ret.
    congr (dunit (_, _)).
    rewrite (set_heap_commut _ (smpre.pre_tws_loc T)) //.
    by rewrite (set_heap_commut _ (smpre.pre_tgts_loc T)) //.
- cbn [bind].
  rewrite (Pr_code_fst (prog_valid (th_dM T))).
  under eq_dlet do rewrite !Pr_code_get !Pr_code_put !Pr_code_get !get_set_heap_neq // hp.
  cbn [bind].
  rewrite [in RHS]bind_assoc (Pr_code_fst (prog_valid (th_dPP T))).
  under eq_dlet do rewrite bind_assoc (Pr_code_fst (prog_valid (th_dPP T))).
  rewrite dlet_commut.
  apply: eq_dlet => pp.
  cbn [bind].
  rewrite Pr_code_put (Pr_code_fst (prog_valid (th_dM T))).
  apply: eq_dlet => x.
  rewrite !Pr_code_put /smpre_rom.pre_read /rom_read.
  cbn [bind].
  rewrite !Pr_code_get !get_set_heap_neq //.
  case hz: (getm _ _) => [y|].
  + cbn [bind].
    rewrite !Pr_code_get !get_set_heap_neq // !Pr_code_put !Pr_code_ret.
    congr (dunit (_, _)).
    rewrite (set_heap_commut _ (smpre.pre_tws_loc T)) //.
    by rewrite (set_heap_commut _ (smpre.pre_tgts_loc T)) //.
  + rewrite bind_assoc !(Pr_code_fst (prog_valid (th_dN T))).
    apply: eq_dlet => y.
    cbn [bind].
    rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq // !Pr_code_put !Pr_code_ret.
    congr (dunit (_, _)).
    rewrite (set_heap_commut _ (smpre.pre_tws_loc T)) //.
    rewrite (set_heap_commut _ (smpre.pre_tgts_loc T)) //.
    rewrite (set_heap_commut _ (smpre.pre_tws_loc T)) //.
    by rewrite (set_heap_commut _ (smpre.pre_tgts_loc T)) //.
Qed.

Lemma memo_query1_run b t h :
  Pr_code (resolve (smpre_cached.SMPRE_cached T C p q b)
    (smpre.PQUERY,(th_T T,th_N T)) t) h = Pr_code (memo_query1 t) h.
Proof.
rewrite /smpre_cached.SMPRE_cached /resolve /= coerce_kleisliE /memo_query1.
case: (C t) => //=.
rewrite !Pr_code_get.
case: (~~ get_heap h smud.ud_rev_loc) => //=.
rewrite !Pr_code_get.
case: (size (get_heap h (smud.ud_tws_loc T)) < p)%nat => //=.
case: (t \notin get_heap h (smud.ud_tws_loc T)) => //=.
rewrite /smud_rom.get_pp.
repeat setoid_rewrite bind_assoc.
cbn [bind].
rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq //.
case hp: (get_heap h (smud.ud_pp_loc T)) => [pp|].
- cbn [bind].
  rewrite !(Pr_code_fst (prog_valid (th_dM T))).
  apply: eq_dlet => x.
  rewrite /smud_rom.read_hash /rom_read.
  repeat setoid_rewrite bind_assoc.
  cbn [bind].
  rewrite !Pr_code_get !get_set_heap_neq //.
  case hz: (getm _ _) => [y|].
  + cbn [bind].
    rewrite !Pr_code_get !get_set_heap_neq // !Pr_code_put !Pr_code_ret.
    congr (dunit (_, _)).
    by rewrite set_heap_commut.
  + rewrite !bind_assoc !(Pr_code_fst (prog_valid (th_dN T))).
    apply: eq_dlet => y.
    cbn [bind].
    rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq // !Pr_code_put !Pr_code_ret.
    congr (dunit (_, _)).
    rewrite (set_heap_commut _ (smud.ud_tws_loc T)) //.
    by rewrite (set_heap_commut _ (smud.ud_tws_loc T)) //.
- cbn [bind].
  rewrite !bind_assoc !(Pr_code_fst (prog_valid (th_dPP T))).
  apply: eq_dlet => pp.
  cbn [bind].
  rewrite !Pr_code_put !(Pr_code_fst (prog_valid (th_dM T))).
  apply: eq_dlet => x.
  rewrite /smud_rom.read_hash /rom_read.
  repeat setoid_rewrite bind_assoc.
  cbn [bind].
  rewrite !Pr_code_get !get_set_heap_neq //.
  case hz: (getm _ _) => [y|].
  + cbn [bind].
    rewrite !Pr_code_get !get_set_heap_neq // !Pr_code_put !Pr_code_ret.
    congr (dunit (_, _)).
    rewrite (set_heap_commut _ (smud.ud_tws_loc T)) //.
    by rewrite (set_heap_commut _ (smud.ud_tws_loc T)) //.
  + rewrite !bind_assoc !(Pr_code_fst (prog_valid (th_dN T))).
    apply: eq_dlet => y.
    cbn [bind].
    rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq // !Pr_code_put !Pr_code_ret.
    congr (dunit (_, _)).
    rewrite (set_heap_commut _ (smud.ud_tws_loc T)) //.
    rewrite (set_heap_commut _ (smud.ud_tws_loc T)) //.
    by rewrite (set_heap_commut _ (smud.ud_tws_loc T)) //.
Qed.

End Query.
