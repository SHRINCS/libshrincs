(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_warm

    Sampling the public seed at initialization is equivalent to sampling
    it at its first use. Both SM-TCR worlds obey this law, including when
    an adversary aborts before requesting the seed. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smud_warm smtcr_warm smtcr_sticky
  grind grind_shadow grind_seed
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr stcrp_option_rom GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Warm.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T).
Context (hPP : LosslessCode (th_dPP T)).

Lemma warm_fixed {A : choiceType} (c : raw_code A) h pp :
  get_heap h (tcr_pp_loc T) = Some pp ->
  completed_preserves (fun s => get_heap s (tcr_pp_loc T) = Some pp) c ->
  (\dlet_(s <- warm T h) completed_run c s) =
  lift_heap (warm T) (completed_run c h).
Proof.
move=> hp hc.
rewrite {1}/warm hp dlet_unit_ext /lift_heap.
transitivity (\dlet_(out <- completed_run c h) dunit out).
- apply: distr_ext => z; by rewrite dlet_dunit_id.
- apply: distr_ext => z.
  apply: eq_in_dlet => // -[a s] hs z'.
  rewrite /warm (hc h hp (a, s) hs).
  by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma warm_search prp pp t m cs h :
  (\dlet_(s <- warm T h) completed_run (search T C Mb enc prp pp t m cs) s) =
  lift_heap (warm T) (completed_run (search T C Mb enc prp pp t m cs) h).
Proof.
eapply warm_frame with (L := [fmap map_loc T]).
- move=> l hl; fmap_invert hl; by [].
- apply: grind_scan.search_valid.
Qed.

Lemma warm_check q b j m ctr h : ready T h ->
  (\dlet_(s <- warm T h) completed_run (check_body T C Mb enc q b j m ctr) s) =
  lift_heap (warm T) (completed_run (check_body T C Mb enc q b j m ctr) h).
Proof.
move=> hi.
case hr: (get_heap h tcr_rev_loc).
- have hp := hi hr.
  case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hp; last by [].
  apply: (warm_fixed _ h pp he).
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
  (\dlet_(s <- warm T h) completed_run (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b) o x) s) =
  lift_heap (warm T) (completed_run (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b) o x) h).
Proof.
move=> ho hi; fmap_invert ho; rewrite /STCRP_option_rom /resolve /= coerce_kleisliE.
- case: x => t m; rewrite /query_body.
  apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> r s.
  apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> tws s'.
  apply: completed_kernel_assert.
  apply: completed_kernel_assert.
  apply: completed_kernel_put; first by apply: warm_put.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T);
    first exact: warm_seed.
  move=> pp s''.
  apply: completed_kernel_bind; first exact: warm_search.
  move=> [[y i]|] s'''; last by rewrite /= /lift_heap dlet_unit_ext dmarginE.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> tgts s''''.
  apply: completed_kernel_put; first by apply: warm_put.
  by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- case: x.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T);
    first exact: warm_seed.
  move=> pp s.
  apply: completed_kernel_put; first by apply: warm_put.
  by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- case: x => j [m ctr]; exact: warm_check hi.
- case: x => t m.
  apply: completed_kernel_assert.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T);
    first exact: warm_seed.
  move=> pp s; exact: warm_read.
- eapply completed_kernel_bind with (c0 := rom_charge 4101 q) (c1 := rom_charge 4101 q);
    first exact: warm_charge.
  move=> u s; exact: warm_read.
Qed.

Lemma warm_adaptive prp cap p q b (L : Locations)
    (sepL : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) h :
  ready T h ->
  (\dlet_(s <- warm T h) completed_run (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b)) s) =
  lift_heap (warm T) (completed_run (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b)) h).
Proof.
move=> hi.
have hloc l : fhas L l -> l.1 != (tcr_pp_loc T).1.
{ move=> hl.
  have hn := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  by move: hn; rewrite he /grind_shadow.locations domm_mkfmap !inE eqxx ?orbT ?orTb. }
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
    by move: hn; rewrite he /grind_shadow.locations domm_mkfmap !inE eqxx ?orbT ?orTb.
  + exact: hloc.
- move=> o x ho s hs; exact: warm_oracle ho hs.
- move=> o x ho; exact: ready_oracle.
- exact: vc.
- exact: hi.
Qed.

Lemma warm_code prp cap p q b (L : Locations)
    (sepL : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) :
  dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b)) empty_heap) =
  \dlet_(pp <- Pr_fst (th_dPP T))
    dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b))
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
