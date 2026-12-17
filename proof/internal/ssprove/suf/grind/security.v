(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.security

    The strong option grinding advantage is bounded by the paid query
    count divided by the common seed and output space size. For FXMSS
    the anchor is read from the tweak and the complete encoded pair is
    retained, so the proof imposes no bound on candidate counters. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability heap_observe byte_sampling reprogram_bytes.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_table smtcr_state smtcr_erasure
  smtcr_shadow_bound smtcr_warm heap_erasure nominal_extra smud_security
  grind grind_shadow.
From Shrincs.internal.ssprove.rom Require Import
  grind_security grind_encoding smtcr_instances grind_erasure.
From Shrincs.internal.ssprove.suf.grind Require Import
  experiment instances shadow warm erasure bound.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr stcrp_option_rom
  GRing.Theory Num.Theory.
Import stcrp_option_strong_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Security.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : smtcr_shadow.row_input T -> option (th_T T * smtcr_shadow.row_input T)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, enc t m i)).
Context (decode_outside : forall x, ~~ C x.1 -> decode x = None).
Context (prp : th_N T -> bool) (cap p q : nat).

Lemma shadow_separate (L : Locations) :
  fseparate L (grind_shadow.locations T Mb) ->
  fseparate L (strong_shadow.locations T Mb).
Proof.
move=> [hs]; constructor.
apply: (fdisjointSr _ hs).
apply/fsubsetP => k hk.
rewrite /strong_shadow.locations domm_mkfmap !inE in hk.
rewrite /grind_shadow.locations domm_mkfmap !inE.
case: (k == (grind_shadow.owners_loc T Mb).1); first by rewrite orTb !orbT.
exact: hk.
Qed.

Lemma original_initial b (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) pp :
  dfst (Pr_code (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
    (erase T Mb (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) =
  dfst (Pr_code (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp))).
Proof.
have hs : fsubmap (stcrp_option_rom.locations T Mb) (grind_shadow.locations T Mb).
{ rewrite /stcrp_option_rom.locations /grind_shadow.locations; fmap_solve. }
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ sep) hs.
have hv := valid_injectLocations _ _ _ _ (fsubmapUl L (grind_shadow.locations T Mb)) vc.
have vp := valid_package_inject_locations _ _ _ _ _ hu
  (pack_valid (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)).
rewrite erase_initial.
apply: (Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)).
apply: grind_security.initial_map_observe.
apply: (fsubmap_fhas _ _ _ hu).
rewrite /stcrp_option_rom.locations; fmap_solve.
Qed.

Lemma original_shadow_output b (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    (c : raw_code bool) (vc : ValidCode L (I_STCRP_option_rom T Mb) c) pp :
  dfst (Pr_code (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
    (set_heap empty_heap (tcr_pp_loc T) (Some pp))) true =
  dfst (Pr_code (code_link c
      (strong_shadow.shadow_game T Mb decode C anchor enc prp cap p q true b))
    (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp)))) true.
Proof.
rewrite -(original_initial b L sep c vc pp) !output_true.
exact: (erasure.erase_event T Mb C anchor enc decode prp cap p q b L sep c vc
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
  `|dfst (Pr_code (code_link c
        (STCRP_option_strong_rom T C Mb anchor enc prp cap p q true))
      empty_heap) true -
    dfst (Pr_code (code_link c
        (STCRP_option_strong_rom T C Mb anchor enc prp cap p q false))
      empty_heap) true|
  <= q%:R / N%:R.
Proof.
have hs := shadow_separate L sep.
rewrite (warm_code T C Mb anchor enc lossPP prp cap p q true L hs c vc).
rewrite (warm_code T C Mb anchor enc lossPP prp cap p q false L hs c vc).
have he b :
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b))
        (set_heap empty_heap (tcr_pp_loc T) (Some pp)))) true =
    (\dlet_(pp <- Pr_fst (th_dPP T))
      dfst (Pr_code (code_link c
          (strong_shadow.shadow_game T Mb decode C anchor enc prp cap p q true b))
        (smtcr_shadow.overlay T (set_heap empty_heap (tcr_pp_loc T) (Some pp))))) true.
{ apply: eq_dlet_at => pp.
  exact: original_shadow_output. }
rewrite (he true) (he false).
exact: (shadow_code_bound T Mb C anchor enc decode decode_enc decode_outside
  prp cap p q lossN lossPP L hs c vc N hN encN injN unifN
  encPP injPP unifPP true).
Qed.

Theorem stcrp_option_strong_rom_bound (A : nom_package) :
  ValidPackage (loc A) (I_STCRP_option_rom T Mb) A_export A ->
  AdvOf (STCRP_option_strong_rom T C Mb anchor enc prp cap p q) A <= q%:R / N%:R.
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

Definition strong_decode (x : smtcr_shadow.row_input shrincs_thf) :
    option (tweak * smtcr_shadow.row_input shrincs_thf) :=
  if wots_c_grind_class x.1 then Some (grinding_anchor x.1, x) else None.

Lemma strong_decode_encoding t m i :
  wots_c_grind_class t -> wots_c_grind_class (wots_c_grind_enc t m i).1 ->
  strong_decode (wots_c_grind_enc t m i) =
    Some (grinding_anchor t, wots_c_grind_enc t m i).
Proof.
move=> _ hc.
by rewrite /strong_decode hc /wots_c_grind_enc /= grinding_encoded_anchor.
Qed.

Lemma strong_decode_outside x :
  ~~ wots_c_grind_class x.1 -> strong_decode x = None.
Proof. by move=> hc; rewrite /strong_decode (negbTE hc). Qed.

Theorem fxmss_grind_strong_rom_bound :
  forall (p q : nat) (A : nom_package),
    ValidPackage (loc A) (I_STCRP_option_rom shrincs_thf (bytes 32))
      A_export A ->
    AdvOf (fxmss_grind_strong_rom_game p q) A <= q%:R / ((2 ^ 128)%nat)%:R.
Proof.
move=> p q A vA.
have hb := stcrp_option_strong_rom_bound shrincs_thf (bytes 32)
  wots_c_grind_class grinding_anchor wots_c_grind_enc strong_decode
  strong_decode_encoding strong_decode_outside
  wots_c_grind_prp wots_c_counter_max p q
  (dBytes_lossless 16) (dBytes_lossless 16)
  (256 ^ 16)%nat (byte_card_positive 16)
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform
  shrincs_rom_word shrincs_rom_word_inj shrincs_rom_word_uniform A vA.
by rewrite byte_card_bits in hb.
Qed.
