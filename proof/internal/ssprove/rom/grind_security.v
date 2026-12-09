(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_security

    The random-oracle option grinding bound for every valid adversary. Uniform
    seeds and outputs have the same support size N; HASH and evaluating
    CHECK calls share the enforced budget q. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability heap_observe.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_table smtcr_state smtcr_erasure
  smtcr_shadow_bound smtcr_warm heap_erasure nominal_extra smud_security
  grind grind_shadow grind_erasure grind_shadow_bound grind_warm.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr stcrp_option_rom grind_erasure grind_shadow_bound grind_warm
  GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Security.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : smtcr_shadow.row_input T -> option (th_T T * Mb)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, m)).
Context (decode_outside : forall x, ~~ C x.1 -> decode x = None).
Context (prp : th_N T -> bool) (cap p q : nat).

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
  erase T Mb (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))) =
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

Lemma original_initial b (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) pp :
  dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b))
    (erase T Mb (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) =
  dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp))).
Proof.
have hs : fsubmap (stcrp_option_rom.locations T Mb) (grind_shadow.locations T Mb).
{ rewrite /stcrp_option_rom.locations /grind_shadow.locations; fmap_solve. }
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ sep) hs.
have hv := valid_injectLocations _ _ _ _ (fsubmapUl L (grind_shadow.locations T Mb)) vc.
have vp := valid_package_inject_locations _ _ _ _ _ hu (pack_valid (STCRP_option_rom T C Mb anchor enc prp cap p q b)).
rewrite erase_initial.
apply: (Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)).
apply: initial_map_observe.
apply: (fsubmap_fhas _ _ _ hu).
rewrite /stcrp_option_rom.locations; fmap_solve.
Qed.

Lemma original_shadow_output b (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    (c : raw_code bool) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) pp :
  dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp))) true =
  dfst (Pr_code (code_link c (grind_shadow.shadow_game T Mb decode C anchor enc prp cap p q true b))
    (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp)))) true.
Proof.
rewrite -(original_initial b L sep c vc pp) !output_true.
exact: (erase_event T Mb C anchor enc decode prp cap p q b L sep c vc
  (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp)))
  (fun b => b)).
Qed.

Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (N : nat) (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).

Lemma grinding_code_bound (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    (c : raw_code bool) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) :
  `|dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q true)) empty_heap) true -
    dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q false)) empty_heap) true|
  <= q%:R / N%:R.
Proof.
rewrite (warm_code T C Mb anchor enc lossPP prp cap p q true L sep c vc).
rewrite (warm_code T C Mb anchor enc lossPP prp cap p q false L sep c vc).
have he b :
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c (STCRP_option_rom T C Mb anchor enc prp cap p q b))
        (set_heap empty_heap (tcr_pp_loc T) (Some pp)))) true =
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c (grind_shadow.shadow_game T Mb decode C anchor enc prp cap p q true b))
        (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) true.
{ apply: eq_dlet_at => pp.
  exact: original_shadow_output. }
rewrite (he true) (he false).
exact: (shadow_code_bound T Mb C anchor enc decode decode_enc decode_outside prp cap p q lossN lossPP L sep c vc N hN encN injN unifN
  encPP injPP unifPP true).
Qed.

Theorem stcrp_option_rom_bound (A : nom_package) :
  ValidPackage (loc A) (I_STCRP_option_rom T Mb) A_export A ->
  AdvOf (STCRP_option_rom T C Mb anchor enc prp cap p q) A <= q%:R / N%:R.
Proof.
apply: (adv_nom_ind_extra _ _ _ (I_STCRP_option_rom T Mb) (grind_shadow.locations T Mb)
  (fun x => x <= q%:R / N%:R)).
move=> A' LA vA _ _ _ sep.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (grinding_code_bound LA sep _ vc).
Qed.

End Security.
