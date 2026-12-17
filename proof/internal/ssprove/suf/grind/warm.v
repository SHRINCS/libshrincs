(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.warm

    Initial seed sampling commutes with the strong game. Outside SCHECK
    the public oracles are definitionally the option game's oracles.
    SCHECK either aborts before revelation or keeps the revealed seed. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smud_warm smtcr_warm smtcr_sticky
  grind grind_shadow grind_seed
  completion completed_invariant completed_kernel.
From Shrincs.internal.ssprove.rom Require Import grind_warm.
From Shrincs.internal.ssprove.suf.grind Require Import experiment shadow.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr stcrp_option_rom GRing.Theory.
Import stcrp_option_strong_rom.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Warm.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T).

Lemma check_stable (P : heap -> Prop) q b j m ctr :
  completed_preserves P (rom_charge count_id q) ->
  (forall x, completed_preserves P (read_hash T x)) ->
  completed_preserves P (check_body T C Mb enc q b j m ctr).
Proof.
move=> hcharge hread.
rewrite /check_body /getSome.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => ppo.
case: ppo => [pp|]; last first.
{ move=> h hp out; rewrite probability.assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite probability.assertD_true.
cbn [bind].
apply: completed_get_preserves => tgts.
case: (getm tgts j) => [[t [m0 i0]]|]; last exact: completed_ret_preserves.
case: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0));
  last exact: completed_ret_preserves.
apply: completed_preserves_bind hcharge _ => u.
apply: completed_preserves_bind (hread _) _ => y.
apply: completed_preserves_bind (hread _) _ => y0.
exact: completed_ret_preserves.
Qed.

Lemma other_resolve prp cap p q b o x :
  fhas (I_STCRP_option_rom T Mb) o -> o.1 != stcrp_option.SCHECK ->
  resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b) o x =
  resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b) o x.
Proof. move=> ho; fmap_invert ho; by []. Qed.

Lemma strong_ready prp cap p q b o x :
  fhas (I_STCRP_option_rom T Mb) o ->
  completed_preserves (ready T)
    (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b) o x).
Proof.
move=> ho; case: (eqVneq o.1 stcrp_option.SCHECK) => [he|hne].
- fmap_invert ho; try by [].
  case: x => j [m ctr].
  rewrite /STCRP_option_strong_rom /resolve /= coerce_kleisliE.
  apply: check_stable.
  + exact: ready_charge.
  + exact: ready_read.
- rewrite (other_resolve prp cap p q b o x ho hne).
  exact: ready_oracle.
Qed.

Context (hPP : LosslessCode (th_dPP T)).

Lemma warm_check q b j m ctr h : ready T h ->
  (\dlet_(s <- warm T h) completed_run (check_body T C Mb enc q b j m ctr) s) =
  lift_heap (warm T) (completed_run (check_body T C Mb enc q b j m ctr) h).
Proof.
move=> hi.
case hr: (get_heap h tcr_rev_loc).
- have hp := hi hr.
  case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hp; last by [].
  apply: (warm_fixed T _ h pp he).
  apply: check_stable.
  + move=> s hs out ho.
    have [hm _] := protected_charge_code T s q s (protected_refl T s) out ho.
    exact: hm pp hs.
  + move=> x s hs out ho.
    have [hm _] := protected_read_code T s x s (protected_refl T s) out ho.
    exact: hm pp hs.
- rewrite /check_body.
  cbn [completed_run].
  transitivity (\dlet_(s <- warm T h) dunit ((None : option bool), s)).
  + apply: distr_ext => z.
    apply: eq_in_dlet => // s hs z'.
    by rewrite (warm_get T h tcr_rev_loc erefl s hs) hr completed_assert.
  + by rewrite completed_assert hr /= /lift_heap dlet_unit_ext dmarginE.
Qed.

Lemma warm_oracle prp cap p q b (o : opsig) (x : src o) h :
  fhas (I_STCRP_option_rom T Mb) o -> ready T h ->
  (\dlet_(s <- warm T h)
    completed_run (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b) o x) s) =
  lift_heap (warm T)
    (completed_run (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b) o x) h).
Proof.
move=> ho hi; case: (eqVneq o.1 stcrp_option.SCHECK) => [he|hne].
- fmap_invert ho; try by [].
  case: x => j [m ctr].
  rewrite /STCRP_option_strong_rom /resolve /= coerce_kleisliE.
  exact: warm_check hi.
- rewrite (other_resolve prp cap p q b o x ho hne).
  exact: grind_warm.warm_oracle ho hi.
Qed.

Lemma warm_adaptive prp cap p q b (L : Locations)
    (sepL : fseparate L (strong_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) h :
  ready T h ->
  (\dlet_(s <- warm T h)
    completed_run (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)) s) =
  lift_heap (warm T)
    (completed_run (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)) h).
Proof.
move=> hi.
have hloc l : fhas L l -> l.1 != (tcr_pp_loc T).1.
{ move=> hl.
  have hn := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  by move: hn; rewrite he /strong_shadow.locations domm_mkfmap !inE eqxx ?orbT ?orTb. }
eapply completed_kernel_link with (Inv := ready T) (L := L)
  (I := I_STCRP_option_rom T Mb) (K := warm T).
- move=> s l hl.
  apply: warm_get.
  exact: hloc.
- move=> s l v hl.
  apply: warm_put.
  exact: hloc.
- move=> s l v hl hs; apply: ready_put hs.
  + have hn := notin_has_separate _ _ _ hl sepL.
    apply/negP => /eqP he.
    by move: hn; rewrite he /strong_shadow.locations domm_mkfmap !inE eqxx ?orbT ?orTb.
  + exact: hloc.
- move=> o x ho s hs; exact: warm_oracle ho hs.
- move=> o x ho; exact: strong_ready.
- exact: vc.
- exact: hi.
Qed.

Lemma warm_code prp cap p q b (L : Locations)
    (sepL : fseparate L (strong_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) :
  dfst (Pr_code (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
    empty_heap) =
  \dlet_(pp <- Pr_fst (th_dPP T))
    dfst (Pr_code (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
      (set_heap empty_heap (tcr_pp_loc T) (Some pp))).
Proof.
have hr : ready T empty_heap by rewrite /ready get_empty_heap.
have hd := warm_adaptive prp cap p q b L sepL c vc empty_heap hr.
rewrite {1}/warm get_empty_heap dlet_dmargin_ext in hd.
have hf := congr1 (fun mu => dfst mu) hd.
rewrite dfst_dlet_commut (warm_output T hPP) in hf.
apply: distr_ext => a.
rewrite -completed_fst_some -hf.
rewrite [LHS]dletE [RHS]dletE.
apply: eq_psum => pp.
by rewrite completed_fst_some.
Qed.

End Warm.
