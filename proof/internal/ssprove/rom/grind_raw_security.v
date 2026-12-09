(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_raw_security

    A single raw-tweak target is simulated perfectly by the anchored option
    game. Exhaustion remains an abort and contributes no extra loss. The
    restriction p<=1 excludes the same-anchor returned-target birthday attack. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr_shadow grind grind_shadow grind_security grind_reduction grind_raw_adaptive nominal_extra.
From mathcomp Require Import reals distr realsum.
Import PackageNotation GRing.Theory Num.Theory.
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
Context (prp : th_N T -> bool) (cap p q : nat) (hp : (p <= 1)%nat).
Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (N : nat) (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).

Lemma raw_grinding_code_bound (L : Locations)
    (sep : fseparate L (grind_shadow.locations T Mb))
    (c : raw_code bool) (vc : ValidCode L (stcrp_rom.I_STCRP_rom T Mb) c) :
  `|dfst (Pr_code (code_link c (stcrp_rom.STCRP_rom T C Mb enc prp cap p q true)) empty_heap) true -
    dfst (Pr_code (code_link c (stcrp_rom.STCRP_rom T C Mb enc prp cap p q false)) empty_heap) true|
  <= q%:R / N%:R.
Proof.
have vr := reduction_link_valid T Mb L c vc.
rewrite -(raw_reduction_output T C Mb anchor enc prp cap p q hp true L sep c vc true)
  -(raw_reduction_output T C Mb anchor enc prp cap p q hp false L sep c vc true).
exact: (grinding_code_bound T Mb C anchor enc decode decode_enc decode_outside
  prp cap p q lossN lossPP N hN encN injN unifN encPP injPP unifPP L sep _ vr).
Qed.

Theorem stcrp_rom_bound (A : nom_package) :
  ValidPackage (loc A) (stcrp_rom.I_STCRP_rom T Mb) A_export A ->
  AdvOf (stcrp_rom.STCRP_rom T C Mb enc prp cap p q) A <= q%:R / N%:R.
Proof.
apply: (adv_nom_ind_extra _ _ _ (stcrp_rom.I_STCRP_rom T Mb) (grind_shadow.locations T Mb)
  (fun x => x <= q%:R / N%:R)).
move=> A' LA vA _ _ _ sep.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (raw_grinding_code_bound LA sep _ vc).
Qed.

End Security.
