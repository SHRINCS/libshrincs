(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_security

    TCRX reduces exactly to SM-TCR on canonical partner orbits. The partner
    must be an involution preserving the target class. Uniform seeds and
    outputs have the same support size N. The game's shared HASH/XCHECK
    budget yields q/N for every valid adaptive adversary. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_security tcrx tcrx_orbit tcrx_reduction
  tcrx_coupling tcrx_state tcrx_adaptive tcrx_initial nominal_extra.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Security.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p q : nat).
Context (partnerK : involutive partner)
  (partnerC : forall t, C (partner t) = C t).

Lemma reduction_output b L (sep : fseparate L (extra_locations T))
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (tcrx_rom.I_TCRX_rom T) c) a :
  dfst (Pr_code (code_link (code_link c (R_tcrx T C partner p))
    (smtcr_rom.SMTCR_rom (orbit_thf T) C p q b)) empty_heap) a =
  dfst (Pr_code (code_link c (tcrx_rom.TCRX_rom T C partner p q b))
    empty_heap) a.
Proof.
have hr := fseparate_trans_r _ _ _ (extra_reduction_sub T) sep.
have hs := fseparate_trans_r _ _ _ (extra_shadow_sub T) sep.
have hu := fseparateUl _ _ _ hs (reduction_shadow_sep T).
have vr := valid_reduction_link T C partner p L c vc hr.
rewrite -(backend_initial T C partner p q b _ _ vr hu) code_link_assoc.
exact: (transfer_output T C partner p q partnerK partnerC b L
  (extra_private T L sep) c vc empty_heap a (seed_ready_empty T)).
Qed.

Context (lossN : LosslessCode (th_dN T)) (lossPP : LosslessCode (th_dPP T)).
Context (N : nat) (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).
Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).

Lemma tcrx_code_bound L (sep : fseparate L (extra_locations T))
    (c : raw_code bool) (vc : ValidCode L (tcrx_rom.I_TCRX_rom T) c) :
  `|dfst (Pr_code (code_link c (tcrx_rom.TCRX_rom T C partner p q true))
      empty_heap) true -
    dfst (Pr_code (code_link c (tcrx_rom.TCRX_rom T C partner p q false))
      empty_heap) true| <= q%:R / N%:R.
Proof.
have hr := fseparate_trans_r _ _ _ (extra_reduction_sub T) sep.
have hs := fseparate_trans_r _ _ _ (extra_shadow_sub T) sep.
have hu := fseparateUl _ _ _ hs (reduction_shadow_sep T).
have vr := valid_reduction_link T C partner p L c vc hr.
rewrite -(reduction_output true L sep c vc true)
  -(reduction_output false L sep c vc true).
exact: (smtcr_code_bound (orbit_thf T) lossN lossPP N hN
  encN injN unifN encPP injPP unifPP C p q _ hu _ vr).
Qed.

Theorem tcrx_rom_bound (A : nom_package) :
  ValidPackage (loc A) (tcrx_rom.I_TCRX_rom T) A_export A ->
  AdvOf (tcrx_rom.TCRX_rom T C partner p q) A <= q%:R / N%:R.
Proof.
apply: (adv_nom_ind_extra _ _ _ (tcrx_rom.I_TCRX_rom T) (extra_locations T)
  (fun x => x <= q%:R / N%:R)).
move=> A' LA vA _ _ _ sep.
have hr : fhas A_export RUN by fmap_solve.
have vc := valid_resolve _ _ _ _ RUN tt vA hr.
rewrite /AdvantageE 2!Pr_Pr_code 2!resolve_link.
exact: (tcrx_code_bound LA sep _ vc).
Qed.

End Security.
