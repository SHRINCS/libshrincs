(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_warm

    The public seed may be sampled at initialization or at first use.
    Reuse SM-UD's seed kernel for every SM-PRE oracle and adversary. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_warm smpre smpre_cached smpre_shadow smpre_adaptive
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow GRing.Theory.
#[local] Open Scope package_scope.

Section Warm.
Context (T : thf) (hPP : LosslessCode (th_dPP T)).

Lemma smpre_warm_oracle C p q b (o : opsig) (x : src o) h :
  fhas (I_SMPRE_rom T) o ->
  (\dlet_(s <- warm T h) completed_run (resolve (SMPRE_cached T C p q b) o x) s) =
  lift_heap (warm T) (completed_run (resolve (SMPRE_cached T C p q b) o x) h).
Proof.
move=> ho; fmap_invert ho.
- rewrite /SMPRE_cached /resolve /= coerce_kleisliE.
  apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> revealed s; apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> tws s'; apply: completed_kernel_assert; apply: completed_kernel_assert.
  apply: completed_kernel_put; first by apply: warm_put.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T).
  + exact: warm_seed.
  + move=> pp s''.
    eapply completed_kernel_bind with (c0 := th_dM T) (c1 := th_dM T).
    * exact: warm_dist.
    * move=> m s'''.
      eapply completed_kernel_bind with
        (c0 := read_hash T ((pp, x), m)) (c1 := read_hash T ((pp, x), m)).
      -- exact: warm_read.
      -- move=> y s4.
         apply: completed_kernel_get; first by apply: warm_get.
         move=> tgts s5; apply: completed_kernel_put; first by apply: warm_put.
         by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- case: x.
  rewrite /SMPRE_cached /resolve /= coerce_kleisliE.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T).
  + exact: warm_seed.
  + move=> pp s; apply: completed_kernel_put; first by apply: warm_put.
    by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- case: x => j m.
  rewrite /SMPRE_cached /resolve /= coerce_kleisliE.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> revealed s; apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> tgts s'.
  case: (getm tgts j) => [[t y]|]; last by rewrite /= /lift_heap dlet_unit_ext dmarginE.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T).
  + exact: warm_seed.
  + move=> pp s''.
    eapply completed_kernel_bind with (c0 := rom_charge 4001 q) (c1 := rom_charge 4001 q).
    * exact: warm_charge.
    * move=> u s'''.
      eapply completed_kernel_bind with
        (c0 := read_hash T ((pp, t), m)) (c1 := read_hash T ((pp, t), m)).
      -- exact: warm_read.
      -- move=> z s4; by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- case: x => t m.
  rewrite /SMPRE_cached /resolve /= coerce_kleisliE.
  apply: completed_kernel_assert.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T).
  + exact: warm_seed.
  + move=> pp s; exact: warm_read.
- rewrite /SMPRE_cached /resolve /= coerce_kleisliE.
  eapply completed_kernel_bind with (c0 := rom_charge 4001 q) (c1 := rom_charge 4001 q).
  + exact: warm_charge.
  + move=> u s; exact: warm_read.
Qed.

Lemma smpre_warm_adaptive C p q b (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) h :
  (\dlet_(s <- warm T h) completed_run (code_link c (SMPRE_cached T C p q b)) s) =
  lift_heap (warm T) (completed_run (code_link c (SMPRE_cached T C p q b)) h).
Proof.
have hloc l : fhas L l -> l.1 != (ud_pp_loc T).1.
{ move=> hl; apply: (smpre_adversary_location T L sepL l _ hl).
  rewrite /smpre_shadow.locations; fmap_solve. }
eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
  (I := I_SMPRE_rom T) (K := warm T).
- move=> s l hl; apply: warm_get; exact: hloc.
- move=> s l v hl; apply: warm_put; exact: hloc.
- by [].
- move=> o x ho s _; exact: smpre_warm_oracle.
- by move=> o x ho s _ out hout.
- exact: vc.
- by [].
Qed.

Lemma smpre_warm_code C p q b (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) :
  dfst (Pr_code (code_link c (SMPRE_cached T C p q b)) empty_heap) =
  \dlet_(pp <- Pr_fst (th_dPP T))
    dfst (Pr_code (code_link c (SMPRE_cached T C p q b))
      (set_heap empty_heap (ud_pp_loc T) (Some pp))).
Proof.
have hd := smpre_warm_adaptive C p q b L sepL c vc empty_heap.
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
