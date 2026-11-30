(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_security

    The ROM PRF advantage is at most q/N for every valid adversary when
    the hidden key is uniform on N distinct keys. No losslessness or
    external query-bound assumption is imposed on the adversary. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability heap_observe.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_erasure prf_state prf_adaptive prf_bound prf_warm nominal_extra
  smud_security completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Security.
Context (F : khf).

Lemma prf_initial_observe (L : Locations) key : fhas L (map_loc F) ->
  heap_observe L (prf_initial F key)
    (set_heap empty_heap (prf_k_loc F) (Some key)).
Proof.
move=> hm l hl.
rewrite /prf_initial.
case: (eqVneq l.1 (map_loc F).1) => hn.
- have -> := heap_location_unique L l (map_loc F) hl hm hn.
  by rewrite get_set_heap_eq get_set_heap_neq // get_empty_heap.
- by rewrite get_set_heap_neq.
Qed.

Lemma prf_original_initial p q b (L : Locations)
    (sepL : fseparate L (locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_PRF_rom F) c) key :
  dfst (Pr_code (code_link c (prf_shadow_game F p q b)) (prf_initial F key)) =
  dfst (Pr_code (code_link c (PRF_rom F p q b))
    (set_heap empty_heap (prf_k_loc F) (Some key))).
Proof.
have hs : prf_seeded F (prf_initial F key).
{ by rewrite /prf_seeded prf_initial_key. }
rewrite -(prf_erase_output F p q b L sepL c vc _ hs).
have he : prf_erase F (prf_initial F key) = prf_initial F key.
{ by rewrite /prf_initial !prf_erase_put // prf_erase_empty. }
rewrite he.
have hsub : fsubmap (prf_rom.locations F) (prf_shadow.locations F).
{ rewrite /prf_rom.locations /prf_shadow.locations; fmap_solve. }
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ sepL) hsub.
have hv := valid_injectLocations _ _ _ _ (fsubmapUl L (locations F)) vc.
have vp := valid_package_inject_locations _ _ _ _ _ hu (pack_valid (PRF_rom F p q b)).
apply: (Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)).
apply: prf_initial_observe.
apply: (fsubmap_fhas _ _ _ hu).
rewrite /prf_rom.locations; fmap_solve.
Qed.

Context (hK : LosslessCode (kh_dK F)) (hN : LosslessCode (kh_dN F)).
Context (N : nat) (hpos : (0 < N)%nat)
  (enc : 'I_N -> kh_K F) (henc : injective enc)
  (huniform : Pr_fst (kh_dK F) = dmargin enc (uniform N).π2).

Lemma prf_uniform_mix_le {A : choiceType}
    (Ft Ff : kh_K F -> {distr A / Axioms.R})
    (Hb : kh_K F -> {distr bool / Axioms.R}) z :
  (forall k, `|Ft k z - Ff k z| <= Hb k true) ->
  `|(\dlet_(k <- Pr_fst (kh_dK F)) Ft k) z -
    (\dlet_(k <- Pr_fst (kh_dK F)) Ff k) z| <=
  (\dlet_(k <- Pr_fst (kh_dK F)) Hb k) true.
Proof.
move=> hb.
rewrite huniform !dlet_dmargin !dlet_uniform.
have hn : (0 : Axioms.R) <= (N%:~R : Axioms.R)^-1 by rewrite invr_ge0 ler0z.
rewrite -mulrBl normrM (ger0_norm hn).
apply: ler_wpM2r; first exact: hn.
rewrite -sumrB.
apply: le_trans (ler_norm_sum _ _ _) _.
by apply: ler_sum => k _; exact: hb.
Qed.

Lemma prf_code_bound p q (L : Locations)
    (sepL : fseparate L (locations F))
    (c : raw_code bool) (vc : ValidCode L (I_PRF_rom F) c) :
  `|dfst (Pr_code (code_link c (PRF_rom F p q true)) empty_heap) true -
    dfst (Pr_code (code_link c (PRF_rom F p q false)) empty_heap) true|
  <= q%:R / N%:R.
Proof.
rewrite (prf_warm_code F hK p q true L sepL c vc).
rewrite (prf_warm_code F hK p q false L sepL c vc).
apply: le_trans (_ : _ <=
  (\dlet_(key <- Pr_fst (kh_dK F))
    dmargin (bad_pair (prf_bad F key))
      (completed_run (code_link c (prf_shadow_game F p q false)) (prf_initial F key))) true) _.
- apply: prf_uniform_mix_le => key.
  rewrite -(prf_original_initial p q true L sepL c vc key).
  rewrite -(prf_original_initial p q false L sepL c vc key).
  rewrite !output_true.
  have hb := prf_adaptive_bound F key p q hN L sepL c vc
    (prf_initial F key) (fun b => b) (prf_initial_inv F key).
  rewrite prf_initial_overlay in hb.
  have he : dmargin (bad_pair (prf_bad F key))
      (completed_run (code_link c (prf_shadow_game F p q false)) (prf_initial F key)) true =
      \P_[completed_run (code_link c (prf_shadow_game F p q false)) (prf_initial F key)]
        (bad_pair (prf_bad F key)).
  { rewrite pr_pred1 pr_dmargin.
    apply: eq_pr => out.
    change ((bad_pair (prf_bad F key) out == true) = bad_pair (prf_bad F key) out).
    by case: (bad_pair (prf_bad F key) out). }
  by rewrite he.
- exact: (prf_bad_le F N hpos enc henc huniform p q L sepL c vc).
Qed.

Theorem prf_rom_bound p q (A : nom_package) :
  ValidPackage (loc A) (I_PRF_rom F) A_export A ->
  AdvOf (PRF_rom F p q) A <= q%:R / N%:R.
Proof.
apply: (adv_nom_ind_extra _ _ _ (I_PRF_rom F) (locations F)
  (fun x => x <= q%:R / N%:R)).
move=> A' LA vA _ _ _ sepL.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (prf_code_bound p q LA sepL _ vc).
Qed.

End Security.
