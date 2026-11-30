(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_warm

    Sampling the hidden key at initialization is equivalent to sampling
    it at its first use. Both PRF worlds obey this law, including when
    an adversary aborts before requesting the key. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf completion completed_invariant completed_kernel smud_warm.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Warm.
Context (F : khf) (hK : LosslessCode (kh_dK F)).

Definition prf_warm (h : heap) : {distr heap / Axioms.R} :=
  if get_heap h (prf_k_loc F) is Some _ then dunit h else
    dmargin (fun pp => set_heap h (prf_k_loc F) (Some pp)) (Pr_fst (kh_dK F)).

Lemma prf_warm_get h (l : Location) : l.1 != (prf_k_loc F).1 ->
  forall s, s \in dinsupp (prf_warm h) -> get_heap s l = get_heap h l.
Proof.
move=> hl s.
rewrite /prf_warm.
case: (get_heap h (prf_k_loc F)) => [pp|].
- by move=> /in_dunit ->.
- rewrite dmarginE => /dinsupp_dlet [pp hp hs].
  move: hs; rewrite -in_dinsupp => /in_dunit ->.
  by rewrite get_set_heap_neq.
Qed.

Lemma prf_warm_put h (l : Location) (v : l) : l.1 != (prf_k_loc F).1 ->
  prf_warm (set_heap h l v) = dmargin (fun s => set_heap s l v) (prf_warm h).
Proof.
move=> hl.
rewrite /prf_warm get_set_heap_neq //; try by rewrite eq_sym.
case: (get_heap h (prf_k_loc F)) => [pp|].
- by rewrite dmarginE dlet_unit_ext.
- rewrite [RHS]dmarginE dlet_dmargin_ext [LHS]dmarginE.
  apply: eq_dlet => pp.
  congr (dunit _).
  apply: set_heap_commut.
  exact: hl.
Qed.

Lemma prf_warm_frame (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 != (prf_k_loc F).1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  (\dlet_(s <- prf_warm h) completed_run c s) = lift_heap prf_warm (completed_run c h).
Proof.
eapply completed_kernel_frame with (L := L) (K := prf_warm) (h := h).
- move=> s l hl.
  apply: prf_warm_get.
  exact: hloc.
- move=> s l v hl.
  apply: prf_warm_put.
  exact: hloc.
- exact: vc.
Qed.

Lemma prf_warm_dist {A : choice_type} (d : dist A) h :
  (\dlet_(s <- prf_warm h) completed_run d s) = lift_heap prf_warm (completed_run d h).
Proof.
eapply prf_warm_frame with (L := emptym).
- move=> l hl.
  exfalso; exact: fhas_empty hl.
- exact: prog_valid.
Qed.

Lemma prf_warm_read x h :
  (\dlet_(s <- prf_warm h) completed_run (read_hash F x) s) =
  lift_heap prf_warm (completed_run (read_hash F x) h).
Proof.
eapply prf_warm_frame with (L := [fmap map_loc F]).
- move=> l hl.
  fmap_invert hl; by [].
- rewrite /read_hash /rom_read /map_loc.
  ssprove_valid.
Qed.

Lemma prf_warm_charge q h :
  (\dlet_(s <- prf_warm h) completed_run (rom_charge 4101 q) s) =
  lift_heap prf_warm (completed_run (rom_charge 4101 q) h).
Proof.
eapply prf_warm_frame with (L := [fmap count_loc]).
- move=> l hl.
  fmap_invert hl; by [].
- rewrite /rom_charge /count_loc.
  ssprove_valid.
Qed.

Lemma prf_warm_seed h :
  (\dlet_(s <- prf_warm h) completed_run (get_key F) s) =
  lift_heap prf_warm (completed_run (get_key F) h).
Proof.
case hp: (get_heap h (prf_k_loc F)) => [pp|].
- rewrite {1}/prf_warm hp dlet_unit_ext /get_key.
  cbn [completed_run].
  rewrite hp /= /lift_heap dlet_unit_ext /prf_warm hp.
  by rewrite dmarginE dlet_unit_ext.
- rewrite {1}/prf_warm hp dlet_dmargin_ext /get_key.
  cbn [completed_run].
  rewrite hp completed_dist_bind // /lift_heap dlet_dlet_ext.
  apply: eq_dlet => pp.
  cbn [completed_run].
  rewrite get_set_heap_eq.
  cbn [completed_run].
  rewrite dlet_unit_ext /= /prf_warm get_set_heap_eq.
  by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma prf_warm_oracle p q b (o : opsig) (x : src o) h :
  fhas (I_PRF_rom F) o ->
  (\dlet_(s <- prf_warm h) completed_run (resolve (PRF_rom F p q b) o x) s) =
  lift_heap prf_warm (completed_run (resolve (PRF_rom F p q b) o x) h).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve /query_body.
  apply: completed_kernel_get; first by apply: prf_warm_get.
  move=> ms s.
  apply: completed_kernel_assert.
  apply: completed_kernel_assert.
  apply: completed_kernel_put; first by apply: prf_warm_put.
  eapply completed_kernel_bind with (c0 := get_key F) (c1 := get_key F).
  + exact: prf_warm_seed.
  + move=> k s'.
    apply: completed_kernel_bind.
    * case: b; [exact: prf_warm_read | exact: prf_warm_dist].
    * move=> y s''.
      apply: completed_kernel_get; first by apply: prf_warm_get.
      move=> ps s'''.
      apply: completed_kernel_put; first by apply: prf_warm_put.
      by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- rewrite hash_resolve /hash_body.
  eapply completed_kernel_bind with
    (c0 := rom_charge 4101 q) (c1 := rom_charge 4101 q).
  + exact: prf_warm_charge.
  + move=> u s.
    apply: completed_kernel_get; first by apply: prf_warm_get.
    move=> qs s'.
    apply: completed_kernel_put; first by apply: prf_warm_put.
    exact: prf_warm_read.
Qed.

Lemma prf_warm_adaptive p q b (L : Locations)
    (sepL : fseparate L (prf_rom.locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) h :
  (\dlet_(s <- prf_warm h) completed_run (code_link c (PRF_rom F p q b)) s) =
  lift_heap prf_warm (completed_run (code_link c (PRF_rom F p q b)) h).
Proof.
have hloc l : fhas L l -> l.1 != (prf_k_loc F).1.
{ move=> hl.
  have hn := notin_has_separate _ _ _ hl sepL.
  apply/negP => /eqP he.
  by move: hn; rewrite he /prf_rom.locations domm_mkfmap !inE eqxx ?orbT ?orTb. }
eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
  (I := I_PRF_rom F) (K := prf_warm).
- move=> s l hl.
  apply: prf_warm_get.
  exact: hloc.
- move=> s l v hl.
  apply: prf_warm_put.
  exact: hloc.
- by [].
- move=> o x ho s _.
  exact: prf_warm_oracle.
- by move=> o x ho s _ out hout.
- exact: vc.
- by [].
Qed.

Lemma prf_warm_weight h : \P_[prf_warm h] predT = 1.
Proof.
rewrite /prf_warm.
case: (get_heap h (prf_k_loc F)) => [pp|].
- by rewrite pr_dunit.
- rewrite pr_dmargin.
  change (\P_[Pr_fst (kh_dK F)] predT = 1).
  by rewrite pr_predT.
Qed.

Lemma prf_warm_output {A : choiceType} (mu : {distr (A * heap) / Axioms.R}) :
  dfst (lift_heap prf_warm mu) = dfst mu.
Proof.
rewrite /lift_heap dfst_dlet_commut [RHS]dmarginE.
apply: eq_dlet => out.
rewrite dmarginE dlet_dmargin_ext /=.
apply: distr_ext => a.
by rewrite dletC prf_warm_weight mul1r.
Qed.

Lemma prf_warm_code p q b (L : Locations)
    (sepL : fseparate L (prf_rom.locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) :
  dfst (Pr_code (code_link c (PRF_rom F p q b)) empty_heap) =
  \dlet_(pp <- Pr_fst (kh_dK F))
    dfst (Pr_code (code_link c (PRF_rom F p q b))
      (set_heap empty_heap (prf_k_loc F) (Some pp))).
Proof.
have hd := prf_warm_adaptive p q b L sepL c vc empty_heap.
rewrite {1}/prf_warm get_empty_heap dlet_dmargin_ext in hd.
have hf := congr1 (fun mu => dfst mu) hd.
rewrite dfst_dlet_commut prf_warm_output in hf.
apply: distr_ext => a.
rewrite -completed_fst_some -hf.
rewrite [LHS]dletE [RHS]dletE.
apply: eq_psum => pp.
by rewrite completed_fst_some.
Qed.

End Warm.
