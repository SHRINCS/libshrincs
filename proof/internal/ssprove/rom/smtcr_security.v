(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_security

    The random-oracle SM-TCR bound for every valid adversary. Uniform
    seeds and outputs have the same support size N; HASH and evaluating
    CHECK calls share the enforced budget q. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability heap_observe.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_table smtcr_state smtcr_erasure
  smtcr_shadow_bound smtcr_warm heap_erasure nominal_extra smud_security.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Security.
Context (T : thf).

Lemma initial_overlay pp :
  smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp)) =
  set_heap (set_heap empty_heap (tcr_pp_loc T) (Some pp)) (map_loc T) emptym.
Proof.
rewrite /smtcr_shadow.overlay get_set_heap_eq !get_set_heap_neq //
  !get_empty_heap splice_nil.
rewrite !remove_row_put //.
have he : remm empty_heap (smtcr_shadow.row_loc T).1 = empty_heap :=
  erase_heap_empty [:: (smtcr_shadow.row_loc T).1].
by rewrite he.
Qed.

Lemma erase_initial pp :
  erase T (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))) =
  set_heap (set_heap empty_heap (tcr_pp_loc T) (Some pp)) (map_loc T) emptym.
Proof.
rewrite initial_overlay !erase_put //.
by rewrite /erase erase_heap_empty.
Qed.

Lemma initial_map_observe (L : Locations) pp : fhas L (map_loc T) ->
  heap_observe L
    (set_heap (set_heap empty_heap (tcr_pp_loc T) (Some pp)) (map_loc T) emptym)
    (set_heap empty_heap (tcr_pp_loc T) (Some pp)).
Proof.
move=> hm l hl.
case: (eqVneq l.1 (map_loc T).1) => hn.
- have -> := heap_location_unique L l (map_loc T) hl hm hn.
  by rewrite get_set_heap_eq get_set_heap_neq // get_empty_heap.
- by rewrite get_set_heap_neq.
Qed.

Lemma original_initial C p q b (L : Locations)
    (sep : fseparate L (smtcr_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMTCR_rom T) c) pp :
  dfst (Pr_code (code_link c (SMTCR_rom T C p q b))
    (erase T (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) =
  dfst (Pr_code (code_link c (SMTCR_rom T C p q b))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp))).
Proof.
have hs : fsubmap (smtcr_rom.locations T) (smtcr_shadow.locations T).
{ rewrite /smtcr_rom.locations /smtcr_shadow.locations; fmap_solve. }
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ sep) hs.
have hv := valid_injectLocations _ _ _ _ (fsubmapUl L (smtcr_shadow.locations T)) vc.
have vp := valid_package_inject_locations _ _ _ _ _ hu (pack_valid (SMTCR_rom T C p q b)).
rewrite erase_initial.
apply: (Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)).
apply: initial_map_observe.
apply: (fsubmap_fhas _ _ _ hu).
rewrite /smtcr_rom.locations; fmap_solve.
Qed.

Lemma original_shadow_output C p q b (L : Locations)
    (sep : fseparate L (smtcr_shadow.locations T))
    (c : raw_code bool) (vc : ValidCode L (I_SMTCR_rom T) c) pp :
  dfst (Pr_code (code_link c (SMTCR_rom T C p q b))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp))) true =
  dfst (Pr_code (code_link c (smtcr_shadow.shadow_game T C p q true b))
    (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp)))) true.
Proof.
rewrite -(original_initial C p q b L sep c vc pp) !output_true.
exact: (erase_event T C p q b L sep c vc
  (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp)))
  (fun b => b)).
Qed.

Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (N : nat) (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).

Lemma smtcr_code_bound C p q (L : Locations)
    (sep : fseparate L (smtcr_shadow.locations T))
    (c : raw_code bool) (vc : ValidCode L (I_SMTCR_rom T) c) :
  `|dfst (Pr_code (code_link c (SMTCR_rom T C p q true)) empty_heap) true -
    dfst (Pr_code (code_link c (SMTCR_rom T C p q false)) empty_heap) true|
  <= q%:R / N%:R.
Proof.
rewrite (warm_code T lossPP C p q true L sep c vc).
rewrite (warm_code T lossPP C p q false L sep c vc).
have he b :
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c (SMTCR_rom T C p q b))
        (set_heap empty_heap (tcr_pp_loc T) (Some pp)))) true =
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c (smtcr_shadow.shadow_game T C p q true b))
        (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) true.
{ apply: eq_dlet_at => pp.
  exact: original_shadow_output. }
rewrite (he true) (he false).
exact: (shadow_code_bound T C p q lossN lossPP L sep c vc N hN encN injN unifN
  encPP injPP unifPP true).
Qed.

Theorem smtcr_rom_bound C p q (A : nom_package) :
  ValidPackage (loc A) (I_SMTCR_rom T) A_export A ->
  AdvOf (SMTCR_rom T C p q) A <= q%:R / N%:R.
Proof.
apply: (adv_nom_ind_extra _ _ _ (I_SMTCR_rom T) (smtcr_shadow.locations T)
  (fun x => x <= q%:R / N%:R)).
move=> A' LA vA _ _ _ sep.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (smtcr_code_bound C p q LA sep _ vc).
Qed.

End Security.
