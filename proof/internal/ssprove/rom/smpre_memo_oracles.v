(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_memo_oracles

    The public SM-PRE oracles and the image-caching proof oracles
    preserve their message/image memoization relation. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smpre smpre_cached smpre_memo_state smpre_memo_read smpre_memo_query.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Oracles.
Context (T : thf) (C : th_T T -> bool) (p q : nat) (b : bool).

Lemma r_memo_getpp :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄
    resolve (smpre_rom.SMPRE_rom T C p q b) (smpre.PGETPP,('unit,th_PP T)) tt
  ≈ resolve (smpre_cached.SMPRE_cached T C p q b) (smpre.PGETPP,('unit,th_PP T)) tt
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 ⦄.
Proof.
rewrite /smpre_rom.SMPRE_rom /smpre_cached.SMPRE_cached /resolve /= !coerce_kleisliE.
eapply r_bind with (m₀ := smpre_rom.pre_get_pp T) (m₁ := smud_rom.get_pp T);
  first exact: r_memo_seed.
move=> pp0 pp1.
apply rpre_hypothesis_rule => h0 h1 [he [hi hp]].
subst pp1.
eapply rpre_weaken_rule with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1);
  last by [].
eapply r_put_lhs with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1).
apply r_put_rhs; apply r_ret.
move=> s0 s1 [s1' [[s0' [[-> ->] ->]] ->]].
split; first by [].
exact: memo_set_rev hi.
Qed.

Lemma r_memo_eval t m :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄
    resolve (smpre_rom.SMPRE_rom T C p q b) (EVAL,(th_T T × th_M T,th_N T)) (t,m)
  ≈ resolve (smpre_cached.SMPRE_cached T C p q b) (EVAL,(th_T T × th_M T,th_N T)) (t,m)
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 ⦄.
Proof.
rewrite /smpre_rom.SMPRE_rom /smpre_cached.SMPRE_cached /resolve /= !coerce_kleisliE.
ssprove_sync => hc.
eapply r_bind with (m₀ := smpre_rom.pre_get_pp T) (m₁ := smud_rom.get_pp T);
  first exact: r_memo_seed.
move=> pp0 pp1.
apply rpre_hypothesis_rule => h0 h1 [he [hi hp]].
subst pp1.
eapply rpre_weaken_rule; first exact: r_memo_read.
by move=> s0 s1 /= [-> ->].
Qed.

Lemma r_memo_hash z :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄
    resolve (smpre_rom.SMPRE_rom T C p q b) (smpre_rom.HASH,(smud_rom.hash_input T,th_N T)) z
  ≈ resolve (smpre_cached.SMPRE_cached T C p q b) (smpre_rom.HASH,(smud_rom.hash_input T,th_N T)) z
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 ⦄.
Proof.
rewrite /smpre_rom.SMPRE_rom /smpre_cached.SMPRE_cached /resolve /= !coerce_kleisliE.
eapply r_bind with (m₀ := smpre_rom.pre_charge q) (m₁ := rom_charge 4001 q);
  first exact: r_memo_charge.
move=> u0 u1.
apply rpre_hypothesis_rule => h0 h1 [_ hi].
eapply rpre_weaken_rule; first exact: r_memo_read.
by move=> s0 s1 /= [-> ->].
Qed.

Lemma r_memo_query t :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄
    resolve (smpre_rom.SMPRE_rom T C p q b) (smpre.PQUERY,(th_T T,th_N T)) t
  ≈ resolve (smpre_cached.SMPRE_cached T C p q b) (smpre.PQUERY,(th_T T,th_N T)) t
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 ⦄.
Proof.
eapply memo_r_pr_code_lhs with (c0' := memo_query0 T C p t).
- move=> h0 h1 _; exact: memo_query0_run.
eapply r_pr_code_rhs with (c1' := memo_query1 T C p t).
- move=> h0 h1 _; exact: memo_query1_run.
rewrite /memo_query0 /memo_query1.
ssprove_sync => hc.
refine (r_get_remember_lhs smpre.pre_rev_loc _ _ (memo_inv T) _ _).
move=> rev0; eapply r_get_remember_rhs => rev1.
eapply (r_fact (rev0 = rev1)).
- move=> h0 h1 [[hi hr0] hr1].
  by rewrite -hr0 -hr1; exact: memo_rev hi.
- move=> <-.
  ssprove_sync => hr.
  eapply rpre_weaken_rule with (pre := fun '(h0,h1) => memo_state T h0 h1);
    last by move=> h0 h1 [[hi _] _].
  refine (r_get_remember_lhs (smpre.pre_tws_loc T) _ _ (memo_inv T) _ _).
  move=> ts0; eapply r_get_remember_rhs => ts1.
  eapply (r_fact (ts0 = ts1)).
  + move=> h0 h1 [[hi ht0] ht1].
    by rewrite -ht0 -ht1; exact: memo_tws hi.
  + move=> <-.
    ssprove_sync => hb.
    ssprove_sync => hf.
    eapply rpre_weaken_rule with (pre := fun '(h0,h1) => memo_state T h0 h1);
      last by move=> h0 h1 [[hi _] _].
    eapply r_bind with (m₀ := smpre_rom.pre_get_pp T) (m₁ := smud_rom.get_pp T);
  first exact: r_memo_seed.
    move=> pp0 pp1.
    apply rpre_hypothesis_rule => h0 h1 [he [hi hp]].
    subst pp1.
    eapply rpre_weaken_rule with (pre := fun '(s0,s1) => memo_state T s0 s1 /\
      get_heap s0 (smpre.pre_pp_loc T) = Some pp0);
      last by move=> s0 s1 /= [-> ->].
    eapply r_scheme_bind; first exact: prog_valid.
    move=> x.
    eapply r_bind.
    * apply: (r_memo_read_frame T (fun '(s0,s1) =>
        get_heap s0 (smpre.pre_pp_loc T) = Some pp0)).
      by move=> s0 s1 tab hp' _; rewrite get_set_heap_neq.
    * move=> y0 y1.
      match goal with
      | |- ⊢ ⦃ ?P ⦄ _ ≈ _ ⦃ _ ⦄ =>
        refine (r_get_remember_lhs (smpre.pre_tgts_loc T) _ _ P _ _)
      end.
      move=> ms.
      eapply r_get_remember_rhs => ys.
      apply rpre_hypothesis_rule => s0 s1 [[[he [[hi' hp'] hm]] hms] hys].
      subst y1.
      eapply rpre_weaken_rule with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1);
        last by [].
      eapply r_put_lhs with (pre := fun '(t0,t1) => t0 = s0 /\ t1 = s1).
      apply r_put_rhs; apply r_put_lhs; apply r_put_rhs; apply r_ret.
      move=> t0 t1 [t1a [[t0a [[t1b [[t0b [[-> ->] ->]] ->]] ->]] ->]].
      split; first by [].
      apply: memo_set_tws.
      have ht := memo_set_target T s0 s1 (size ts0) t x pp0 y0 hi' hp' hm.
      move: hms hys; rewrite /rem_lhs /rem_rhs /get_side /= => hms hys.
      by rewrite hms hys in ht.
Qed.

Lemma r_memo_check j m :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄
    resolve (smpre_rom.SMPRE_rom T C p q b) (smpre.PCHECK,('nat × th_M T,'bool)) (j,m)
  ≈ resolve (smpre_cached.SMPRE_cached T C p q b) (smpre.PCHECK,('nat × th_M T,'bool)) (j,m)
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 ⦄.
Proof.
rewrite /smpre_rom.SMPRE_rom /smpre_cached.SMPRE_cached /resolve /= !coerce_kleisliE.
refine (r_get_remember_lhs smpre.pre_rev_loc _ _ (memo_inv T) _ _).
move=> rev0; eapply r_get_remember_rhs => rev1.
eapply (r_fact (rev0 = rev1)).
- move=> h0 h1 [[hi hr0] hr1].
  by rewrite -hr0 -hr1; exact: memo_rev hi.
- move=> <-.
  ssprove_sync => hr.
  eapply r_get_remember_lhs => ms.
  eapply r_get_remember_rhs => ys.
  apply rpre_hypothesis_rule => h0 h1 [[[[hi hr0] hr1] hms] hys].
  have ht := memo_tgts T h0 h1 hi j.
  move: hms hys; rewrite /rem_lhs /rem_rhs /get_side /= => hms hys.
  rewrite hms hys in ht.
  case hj: (getm ms j) => [[t x]|] in ht *.
  + case: ht => pp [y [hp [hy hm]]].
    rewrite hy.
    eapply memo_r_pr_code_lhs with (c0' :=
      smpre_rom.pre_charge q ;;
      z ← smpre_rom.pre_read T ((pp,t),m) ;;
      z0 ← smpre_rom.pre_read T ((pp,t),x) ;;
      ret (if b then z == z0 else false)).
    { move=> s0 s1 /= [-> _].
      by rewrite Pr_code_get hp. }
    eapply r_pr_code_rhs with (c1' :=
      rom_charge 4001 q ;;
      z ← smud_rom.read_hash T ((pp,t),m) ;;
      ret (if b then z == y else false)).
    { move=> s0 s1 /= [_ ->].
      by rewrite Pr_code_get -(memo_pp T h0 h1 hi) hp. }
    set P : precond := fun '(s0,s1) =>
      getm (get_heap s0 (smpre_rom.pre_map_loc T)) ((pp,t),x) = Some y.
    eapply rpre_weaken_rule with (pre := fun '(s0,s1) => memo_state T s0 s1 /\ P (s0,s1));
      last by move=> s0 s1 /= [-> ->].
    eapply r_bind with (m₀ := smpre_rom.pre_charge q) (m₁ := rom_charge 4001 q).
    * apply: (r_memo_charge_frame T P).
      by move=> s0 s1 n; rewrite /P get_set_heap_neq.
    * move=> u0 u1.
      eapply rpre_weaken_rule with (pre := fun '(s0,s1) => memo_state T s0 s1 /\ P (s0,s1));
        last by move=> s0 s1 [_ h].
      eapply r_bind with (m₀ := smpre_rom.pre_read T ((pp,t),m))
        (m₁ := smud_rom.read_hash T ((pp,t),m)).
      -- apply: (r_memo_read_frame T P).
         move=> s0 s1 tab hp' hext.
         rewrite /P get_set_heap_eq.
         exact: hext hp'.
      -- move=> z0 z1.
         eapply memo_r_pr_code_lhs with (c0' := ret (if b then z0 == y else false)).
         { move=> s0 s1 [he [[hi' hp'] _]].
           by rewrite /smpre_rom.pre_read /rom_read Pr_code_get hp'. }
         apply r_ret.
         by move=> s0 s1 [-> [[hi' _] _]].
  + rewrite ht.
    apply r_ret.
    by move=> s0 s1 /= [-> ->].
Qed.

End Oracles.
