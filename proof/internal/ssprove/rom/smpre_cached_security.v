(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_cached_security

    The image-caching random-oracle SM-PRE advantage is at most q/M + q/N.
    M is the uniform hidden-input support and N the uniform output
    support. The shared HASH/CHECK budget is enforced inside the game;
    target cap and free EVAL calls introduce no additional factor. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability heap_observe.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_bound smud_numeric smud_security
  smpre smpre_cached smpre_shadow smpre_state smpre_adaptive smpre_hidden smpre_image_bound
  smpre_erasure smpre_warm nominal_extra completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Security.
Context (T : thf).

Lemma smpre_erase_initial pp :
  smpre_erase T (shadow_initial T pp) =
  set_heap (set_heap empty_heap (ud_pp_loc T) (Some pp)) (map_loc T) emptym.
Proof.
by rewrite /shadow_initial smpre_erase_put // smpre_erase_plants
  smpre_erase_put // smpre_erase_empty.
Qed.

Lemma smpre_original_initial C p q b (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) pp :
  dfst (Pr_code (code_link c (smpre_shadow_game T C p q true b)) (shadow_initial T pp)) =
  dfst (Pr_code (code_link c (SMPRE_cached T C p q b))
    (set_heap empty_heap (ud_pp_loc T) (Some pp))).
Proof.
rewrite -(smpre_erase_output T C p q b L sepL c vc).
have hs : fsubmap (smpre_cached.locations T) (smpre_shadow.locations T).
{ rewrite /smpre_cached.locations /smpre_shadow.locations; fmap_solve. }
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ sepL) hs.
have hv := valid_injectLocations _ _ _ _ (fsubmapUl L (smpre_shadow.locations T)) vc.
have vp := valid_package_inject_locations _ _ _ _ _ hu (pack_valid (SMPRE_cached T C p q b)).
rewrite smpre_erase_initial.
apply: (Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)).
apply: initial_map_observe.
apply: (fsubmap_fhas _ _ _ hu).
rewrite /smpre_cached.locations; fmap_solve.
Qed.

Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T))
  (hPP : LosslessCode (th_dPP T)).
Context (M N : nat) (hMpos : (0 < M)%nat) (hNpos : (0 < N)%nat)
  (encM : 'I_M -> th_M T) (hencM : injective encM)
  (uniformM : Pr_fst (th_dM T) = dmargin encM (uniform M).π2)
  (encN : 'I_N -> th_N T) (hencN : injective encN)
  (uniformN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).

Lemma smpre_shadow_code_bound C p q (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) pp (E : pred A) :
  `|\P_[Pr_code (code_link c (smpre_shadow_game T C p q true true)) (shadow_initial T pp)]
      [pred out | E out.1] -
    \P_[Pr_code (code_link c (smpre_shadow_game T C p q true false)) (shadow_initial T pp)]
      [pred out | E out.1]| <= q%:R / M%:R + q%:R / N%:R.
Proof.
have hi : smpre_inv T C (shadow_initial T pp).
{ split; first exact: (proj1 (initial_numeric T C q pp)).
  by rewrite /smpre_targets_valid /shadow_initial !get_set_heap_neq //;
    move=> j t y; rewrite get_empty_heap emptymE. }
have hb := smpre_adaptive_bound T C p q hM hN hPP L sepL c vc
  (shadow_initial T pp) E hi.
rewrite initial_overlay in hb.
apply: le_trans hb _.
set mu := completed_run _ _.
change (\P_[mu] [predU bad_pair (smud_shadow.bad T) &
  bad_pair (fun h => get_heap h image_loc)] <= q%:R / M%:R + q%:R / N%:R).
apply: le_trans (ler_pr_or _ _ _) _.
apply: lerD.
- exact: (smpre_hidden_bad_le T C q hM hN M hMpos encM hencM uniformM p L sepL c vc pp).
- exact: (smpre_image_bad_le T C q N hM hN hPP hNpos encN hencN uniformN p L sepL c vc pp).
Qed.

Lemma smpre_seeded_code_bound C p q (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    (c : raw_code bool) (vc : ValidCode L (I_SMPRE_rom T) c) pp :
  `|dfst (Pr_code (code_link c (SMPRE_cached T C p q true))
      (set_heap empty_heap (ud_pp_loc T) (Some pp))) true -
    dfst (Pr_code (code_link c (SMPRE_cached T C p q false))
      (set_heap empty_heap (ud_pp_loc T) (Some pp))) true| <= q%:R / M%:R + q%:R / N%:R.
Proof.
rewrite -(smpre_original_initial C p q true L sepL c vc pp).
rewrite -(smpre_original_initial C p q false L sepL c vc pp).
rewrite !output_true.
exact: (smpre_shadow_code_bound C p q L sepL c vc pp (fun b => b)).
Qed.

Lemma smpre_code_bound C p q (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    (c : raw_code bool) (vc : ValidCode L (I_SMPRE_rom T) c) :
  `|dfst (Pr_code (code_link c (SMPRE_cached T C p q true)) empty_heap) true -
    dfst (Pr_code (code_link c (SMPRE_cached T C p q false)) empty_heap) true|
  <= q%:R / M%:R + q%:R / N%:R.
Proof.
rewrite (smpre_warm_code T hPP C p q true L sepL c vc).
rewrite (smpre_warm_code T hPP C p q false L sepL c vc).
apply: dlet_diff_le; first by rewrite addr_ge0 // divr_ge0 ?ler0n.
move=> pp; exact: smpre_seeded_code_bound.
Qed.

Theorem smpre_cached_bound C p q (A : nom_package) :
  ValidPackage (loc A) (I_SMPRE_rom T) A_export A ->
  AdvOf (SMPRE_cached T C p q) A <= q%:R / M%:R + q%:R / N%:R.
Proof.
apply: (adv_nom_ind_extra _ _ _ (I_SMPRE_rom T) (smpre_shadow.locations T)
  (fun x => x <= q%:R / M%:R + q%:R / N%:R)).
move=> A' LA vA _ _ _ sepL.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (smpre_code_bound C p q LA sepL _ vc).
Qed.

End Security.
