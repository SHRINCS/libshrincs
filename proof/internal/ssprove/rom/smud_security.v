(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_security

    The random-oracle SM-UD bound for every valid adversary. The enforced
    HASH cap is the only factor; challenge count and free EVAL calls do
    not enter the bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability heap_observe.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smud smud_shadow smud_bound smud_seeded smud_erasure smud_warm nominal_extra.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma output_true (c : raw_code bool) h :
  dfst (Pr_code c h) true = \P_[Pr_code c h] [pred out | out.1].
Proof.
rewrite pr_pred1 pr_dmargin.
apply: eq_pr => -[a s].
by case: a.
Qed.

Section Security.
Context (T : thf).

Lemma erase_initial pp :
  erase T (shadow_initial T pp) =
  set_heap (set_heap empty_heap (ud_pp_loc T) (Some pp)) (map_loc T) emptym.
Proof.
rewrite /shadow_initial erase_put // erase_plants erase_put // erase_empty.
by [].
Qed.

Lemma initial_map_observe (L : Locations) pp : fhas L (map_loc T) ->
  heap_observe L
    (set_heap (set_heap empty_heap (ud_pp_loc T) (Some pp)) (map_loc T) emptym)
    (set_heap empty_heap (ud_pp_loc T) (Some pp)).
Proof.
move=> hm l hl.
case: (eqVneq l.1 (map_loc T).1) => hn.
- have -> := heap_location_unique L l (map_loc T) hl hm hn.
  by rewrite get_set_heap_eq get_set_heap_neq // get_empty_heap.
- by rewrite get_set_heap_neq.
Qed.

Lemma original_initial C p q b (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c) pp :
  dfst (Pr_code (code_link c (SMUD_rom T C p q b)) (erase T (shadow_initial T pp))) =
  dfst (Pr_code (code_link c (SMUD_rom T C p q b))
    (set_heap empty_heap (ud_pp_loc T) (Some pp))).
Proof.
have hs : fsubmap (smud_rom.locations T) (smud_shadow.locations T).
{ rewrite /smud_rom.locations /smud_shadow.locations; fmap_solve. }
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ sepL) hs.
have hv := valid_injectLocations _ _ _ _ (fsubmapUl L (smud_shadow.locations T)) vc.
have vp := valid_package_inject_locations _ _ _ _ _ hu (pack_valid (SMUD_rom T C p q b)).
rewrite erase_initial.
apply: (Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)).
apply: initial_map_observe.
apply: (fsubmap_fhas _ _ _ hu).
rewrite /smud_rom.locations; fmap_solve.
Qed.

Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T))
  (hPP : LosslessCode (th_dPP T)).
Context (N : nat) (hpos : (0 < N)%nat)
  (enc : 'I_N -> th_M T) (henc : injective enc)
  (huniform : Pr_fst (th_dM T) = dmargin enc (uniform N).π2).

Lemma seeded_code_bound C p q (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    (c : raw_code bool) (vc : ValidCode L (I_SMUD_rom T) c) pp :
  `|dfst (Pr_code (code_link c (SMUD_rom T C p q true))
      (set_heap empty_heap (ud_pp_loc T) (Some pp))) true -
    dfst (Pr_code (code_link c (SMUD_rom T C p q false))
      (set_heap empty_heap (ud_pp_loc T) (Some pp))) true| <= q%:R / N%:R.
Proof.
have hs : seeded T (shadow_initial T pp).
{ by rewrite /seeded initial_seed. }
have hb := shadow_code_bound T hM hN N hpos enc henc huniform hPP
  C p q L sepL c vc pp (fun b => b).
rewrite -(erase_seeded_event T hM C p q true L sepL c vc _ (fun b => b) hs) in hb.
rewrite -(erase_seeded_event T hM C p q false L sepL c vc _ (fun b => b) hs) in hb.
rewrite -2!output_true in hb.
rewrite (original_initial C p q true L sepL c vc pp) in hb.
rewrite (original_initial C p q false L sepL c vc pp) in hb.
exact: hb.
Qed.

Lemma smud_code_bound C p q (L : Locations)
    (sepL : fseparate L (smud_shadow.locations T))
    (c : raw_code bool) (vc : ValidCode L (I_SMUD_rom T) c) :
  `|dfst (Pr_code (code_link c (SMUD_rom T C p q true)) empty_heap) true -
    dfst (Pr_code (code_link c (SMUD_rom T C p q false)) empty_heap) true|
  <= q%:R / N%:R.
Proof.
rewrite (warm_code T hPP C p q true L sepL c vc).
rewrite (warm_code T hPP C p q false L sepL c vc).
apply: dlet_diff_le; first by rewrite divr_ge0 ?ler0n.
move=> pp.
exact: seeded_code_bound.
Qed.

Theorem smud_rom_bound C p q (A : nom_package) :
  ValidPackage (loc A) (I_SMUD_rom T) A_export A ->
  AdvOf (SMUD_rom T C p q) A <= q%:R / N%:R.
Proof.
apply: (adv_nom_ind_extra _ _ _ (I_SMUD_rom T) (smud_shadow.locations T)
  (fun x => x <= q%:R / N%:R)).
move=> A' LA vA _ _ _ sepL.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (smud_code_bound C p q LA sepL _ vc).
Qed.

End Security.
