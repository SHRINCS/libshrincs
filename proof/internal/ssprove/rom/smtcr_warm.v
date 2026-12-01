(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_warm

    Sampling the public seed at initialization is equivalent to sampling
    it at its first use. Both SM-TCR worlds obey this law, including when
    an adversary aborts before requesting the seed. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smud_warm completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Warm.
Context (T : thf) (hPP : LosslessCode (th_dPP T)).

Definition warm (h : heap) : {distr heap / Axioms.R} :=
  if get_heap h (tcr_pp_loc T) is Some _ then dunit h else
    dmargin (fun pp => set_heap h (tcr_pp_loc T) (Some pp)) (Pr_fst (th_dPP T)).

Lemma warm_get h (l : Location) : l.1 != (tcr_pp_loc T).1 ->
  forall s, s \in dinsupp (warm h) -> get_heap s l = get_heap h l.
Proof.
move=> hl s.
rewrite /warm.
case: (get_heap h (tcr_pp_loc T)) => [pp|].
- by move=> /in_dunit ->.
- rewrite dmarginE => /dinsupp_dlet [pp hp hs].
  move: hs; rewrite -in_dinsupp => /in_dunit ->.
  by rewrite get_set_heap_neq.
Qed.

Lemma warm_put h (l : Location) (v : l) : l.1 != (tcr_pp_loc T).1 ->
  warm (set_heap h l v) = dmargin (fun s => set_heap s l v) (warm h).
Proof.
move=> hl.
rewrite /warm get_set_heap_neq //; try by rewrite eq_sym.
case: (get_heap h (tcr_pp_loc T)) => [pp|].
- by rewrite dmarginE dlet_unit_ext.
- rewrite [RHS]dmarginE dlet_dmargin_ext [LHS]dmarginE.
  apply: eq_dlet => pp.
  congr (dunit _).
  apply: set_heap_commut.
  exact: hl.
Qed.

Lemma warm_frame (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 != (tcr_pp_loc T).1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  (\dlet_(s <- warm h) completed_run c s) = lift_heap warm (completed_run c h).
Proof.
eapply completed_kernel_frame with (L := L) (K := warm) (h := h).
- move=> s l hl.
  apply: warm_get.
  exact: hloc.
- move=> s l v hl.
  apply: warm_put.
  exact: hloc.
- exact: vc.
Qed.

Lemma warm_dist {A : choice_type} (d : dist A) h :
  (\dlet_(s <- warm h) completed_run d s) = lift_heap warm (completed_run d h).
Proof.
eapply warm_frame with (L := emptym).
- move=> l hl.
  exfalso; exact: fhas_empty hl.
- exact: prog_valid.
Qed.

Lemma warm_read x h :
  (\dlet_(s <- warm h) completed_run (read_hash T x) s) =
  lift_heap warm (completed_run (read_hash T x) h).
Proof.
eapply warm_frame with (L := [fmap map_loc T]).
- move=> l hl.
  fmap_invert hl; by [].
- rewrite /read_hash /rom_read /map_loc.
  ssprove_valid.
Qed.

Lemma warm_charge q h :
  (\dlet_(s <- warm h) completed_run (rom_charge 4101 q) s) =
  lift_heap warm (completed_run (rom_charge 4101 q) h).
Proof.
eapply warm_frame with (L := [fmap count_loc]).
- move=> l hl.
  fmap_invert hl; by [].
- rewrite /rom_charge /count_loc.
  ssprove_valid.
Qed.

Lemma warm_seed h :
  (\dlet_(s <- warm h) completed_run (get_pp T) s) =
  lift_heap warm (completed_run (get_pp T) h).
Proof.
case hp: (get_heap h (tcr_pp_loc T)) => [pp|].
- rewrite {1}/warm hp dlet_unit_ext /get_pp.
  cbn [completed_run].
  rewrite hp /= /lift_heap dlet_unit_ext /warm hp.
  by rewrite dmarginE dlet_unit_ext.
- rewrite {1}/warm hp dlet_dmargin_ext /get_pp.
  cbn [completed_run].
  rewrite hp completed_dist_bind // /lift_heap dlet_dlet_ext.
  apply: eq_dlet => pp.
  cbn [completed_run].
  rewrite get_set_heap_eq.
  cbn [completed_run].
  rewrite dlet_unit_ext /= /warm get_set_heap_eq.
  by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma warm_oracle C p q b (o : opsig) (x : src o) h :
  fhas (I_SMTCR_rom T) o ->
  (\dlet_(s <- warm h) completed_run (resolve (SMTCR_rom T C p q b) o x) s) =
  lift_heap warm (completed_run (resolve (SMTCR_rom T C p q b) o x) h).
Proof.
move=> ho; fmap_invert ho; rewrite /SMTCR_rom /resolve /= coerce_kleisliE.
- case: x => t m; rewrite /query_body.
  apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> r s.
  apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> tws s'.
  apply: completed_kernel_assert.
  apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> tgts s''.
  apply: completed_kernel_put; first by apply: warm_put.
  apply: completed_kernel_put; first by apply: warm_put.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T);
    first exact: warm_seed.
  move=> pp s'''; exact: warm_read.
- case: x.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T);
    first exact: warm_seed.
  move=> pp s.
  apply: completed_kernel_put; first by apply: warm_put.
  by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- case: x => j m; rewrite /check_body.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> r s.
  apply: completed_kernel_assert.
  apply: completed_kernel_get; first by apply: warm_get.
  move=> tgts s'.
  case: (getm tgts j) => [[t m0]|]; last by
    rewrite /= /lift_heap dlet_unit_ext dmarginE.
  eapply completed_kernel_bind with (c0 := rom_charge 4101 q) (c1 := rom_charge 4101 q);
    first exact: warm_charge.
  move=> u s''.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T);
    first exact: warm_seed.
  move=> pp s'''.
  eapply completed_kernel_bind with
    (c0 := read_hash T ((pp, t), m)) (c1 := read_hash T ((pp, t), m));
    first exact: warm_read.
  move=> y s''''.
  eapply completed_kernel_bind with
    (c0 := read_hash T ((pp, t), m0)) (c1 := read_hash T ((pp, t), m0));
    first exact: warm_read.
  move=> y0 s'''''.
  by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- case: x => t m.
  apply: completed_kernel_assert.
  eapply completed_kernel_bind with (c0 := get_pp T) (c1 := get_pp T);
    first exact: warm_seed.
  move=> pp s; exact: warm_read.
- eapply completed_kernel_bind with (c0 := rom_charge 4101 q) (c1 := rom_charge 4101 q);
    first exact: warm_charge.
  move=> u s; exact: warm_read.
Qed.

Lemma warm_adaptive C p q b (L : Locations)
    (sepL : fseparate L (smtcr_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMTCR_rom T) c) h :
  (\dlet_(s <- warm h) completed_run (code_link c (SMTCR_rom T C p q b)) s) =
  lift_heap warm (completed_run (code_link c (SMTCR_rom T C p q b)) h).
Proof.
have hloc l : fhas L l -> l.1 != (tcr_pp_loc T).1.
{ move=> hl.
  have hn := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  by move: hn; rewrite he /smtcr_shadow.locations domm_mkfmap !inE eqxx ?orbT ?orTb. }
eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
  (I := I_SMTCR_rom T) (K := warm).
- move=> s l hl.
  apply: warm_get.
  exact: hloc.
- move=> s l v hl.
  apply: warm_put.
  exact: hloc.
- by [].
- move=> o x ho s _.
  exact: warm_oracle.
- by move=> o x ho s _ out hout.
- exact: vc.
- by [].
Qed.

Lemma warm_weight h : \P_[warm h] predT = 1.
Proof.
rewrite /warm.
case: (get_heap h (tcr_pp_loc T)) => [pp|].
- by rewrite pr_dunit.
- rewrite pr_dmargin.
  change (\P_[Pr_fst (th_dPP T)] predT = 1).
  by rewrite pr_predT.
Qed.

Lemma warm_output {A : choiceType} (mu : {distr (A * heap) / Axioms.R}) :
  dfst (lift_heap warm mu) = dfst mu.
Proof.
rewrite /lift_heap dfst_dlet_commut [RHS]dmarginE.
apply: eq_dlet => out.
rewrite dmarginE dlet_dmargin_ext /=.
apply: distr_ext => a.
by rewrite dletC warm_weight mul1r.
Qed.

Lemma warm_code C p q b (L : Locations)
    (sepL : fseparate L (smtcr_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMTCR_rom T) c) :
  dfst (Pr_code (code_link c (SMTCR_rom T C p q b)) empty_heap) =
  \dlet_(pp <- Pr_fst (th_dPP T))
    dfst (Pr_code (code_link c (SMTCR_rom T C p q b))
      (set_heap empty_heap (tcr_pp_loc T) (Some pp))).
Proof.
have hd := warm_adaptive C p q b L sepL c vc empty_heap.
rewrite {1}/warm get_empty_heap dlet_dmargin_ext in hd.
have hf := congr1 (fun mu => dfst mu) hd.
rewrite dfst_dlet_commut warm_output in hf.
apply: distr_ext => a.
rewrite -completed_fst_some -hf.
rewrite [LHS]dletE [RHS]dletE.
apply: eq_psum => pp.
by rewrite completed_fst_some.
Qed.

End Warm.
