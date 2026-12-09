(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_raw_adaptive

    The single-target adapter exactly preserves every successful observable
    result, including adversaries that abort after an exhausted search. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability heap_observe.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow grind_transport grind_normalize grind_seed grind_reduction
  grind_raw_state grind_raw_coupling.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr.
#[local] Open Scope package_scope.

Section Adaptive.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat) (hp : (p <= 1)%nat).

Lemma raw_adaptive_transfer b (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_rom.I_STCRP_rom T Mb) c) h : ready T h ->
  Pr_code (code_link c (reduced_game T C Mb anchor enc prp cap p q b))
    (normalize T anchor h) =
  dmargin (tw_pair (normalize T anchor))
    (Pr_code (code_link c (stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)) h).
Proof.
move=> hi.
have hf l (hl : fhas L l) l' (hl' : fhas (grind_shadow.locations T Mb) l') : l.1 != l'.1.
{ have hn := notin_has_separate _ _ _ hl sep.
  apply/negP => /eqP he.
  move/negP: hn; apply.
  rewrite he.
  exact: fhas_in hl'. }
eapply pr_transport_link with (P := ready T) (L := L)
  (I := stcrp_rom.I_STCRP_rom T Mb).
- move=> s l hl; apply: normalize_get.
  apply: (hf l hl (tcr_tws_loc T)); by rewrite /grind_shadow.locations; fmap_solve.
- move=> s l v hl; apply: normalize_put.
  apply: (hf l hl (tcr_tws_loc T)); by rewrite /grind_shadow.locations; fmap_solve.
- move=> s l v hl hs; apply: ready_put hs.
  + apply: (hf l hl tcr_rev_loc); by rewrite /grind_shadow.locations; fmap_solve.
  + apply: (hf l hl (tcr_pp_loc T)); by rewrite /grind_shadow.locations; fmap_solve.
- move=> o x ho s hs; exact: (raw_oracle_transfer T C Mb anchor enc prp cap p q hp b o x s ho hs).
- move=> o x ho; exact: raw_ready_oracle.
- exact: vc.
- exact: hi.
Qed.

Lemma normalize_empty_observe (L : Locations) : fhas L (tcr_tws_loc T) ->
  heap_observe L (normalize T anchor empty_heap) empty_heap.
Proof.
move=> ht l hl.
case: (eqVneq l.1 (tcr_tws_loc T).1) => hn.
- have -> := heap_location_unique L l (tcr_tws_loc T) hl ht hn.
  by rewrite normalize_tws !get_empty_heap.
- by rewrite normalize_get.
Qed.

Lemma raw_reduction_output b (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_rom.I_STCRP_rom T Mb) c) a :
  dfst (Pr_code (code_link (code_link c (R_grind T Mb))
    (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)) empty_heap) a =
  dfst (Pr_code (code_link c (stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)) empty_heap) a.
Proof.
have vr := reduction_link_valid T Mb L c vc.
have hs : fsubmap (stcrp_option_rom.locations T Mb) (grind_shadow.locations T Mb).
{ rewrite /stcrp_option_rom.locations /grind_shadow.locations; fmap_solve. }
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ sep) hs.
have hv := valid_injectLocations _ _ _ _ (fsubmapUl L (grind_shadow.locations T Mb)) vr.
have vp := valid_package_inject_locations _ _ _ _ _ hu
  (pack_valid (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b)).
have ht : fhas (unionm L (grind_shadow.locations T Mb)) (tcr_tws_loc T).
{ apply: (fsubmap_fhas _ _ _ hu).
  rewrite /stcrp_option_rom.locations; fmap_solve. }
have he := Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)
  _ _ (normalize_empty_observe _ ht).
rewrite -he code_link_assoc.
have hi : ready T empty_heap by rewrite /ready get_empty_heap.
change (link (R_grind T Mb)
  (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b))
  with (reduced_game T C Mb anchor enc prp cap p q b).
rewrite (raw_adaptive_transfer b L sep c vc empty_heap hi).
by rewrite dmarginE dlet_dmargin_ext [in RHS]dmarginE.
Qed.

End Adaptive.
