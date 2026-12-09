(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_deferred

    Adaptive seed deferral retains the heap of every aborted execution. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow smtcr_seed_kernel smtcr_deferral smtcr_phase
  grind grind_shadow grind_deferral grind_phase
  completion completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_deferral grind_phase.
#[local] Open Scope package_scope.

Lemma defer_adaptive (T : thf) (Mb : choice_type)
    (C : th_T T -> bool) (anchor : th_T T -> th_T T)
    (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
    (decode : row_input T -> option (th_T T * Mb)) prp cap p q b
    (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T))
    (L : Locations) (sep : fseparate L (locations T Mb))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) h :
  phase_inv T h ->
  (\dlet_(s <- defer_seed T h)
    completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false b)) s) =
  lift_heap (defer_seed T)
    (completed_run (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false b)) h).
Proof.
move=> hi.
have hf l (hl : fhas L l) l' (hl' : fhas (locations T Mb) l') : l.1 != l'.1.
{ have hn := notin_has_separate _ _ _ hl sep.
  apply/negP => /eqP he.
  move/negP: hn; apply.
  rewrite he.
  exact: fhas_in hl'. }
eapply completed_kernel_link with (Inv := phase_inv T) (L := L)
  (I := stcrp_option_rom.I_STCRP_option_rom T Mb) (K := defer_seed T).
- move=> s l hl; apply: defer_get.
  apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
- move=> s l v hl; apply: defer_put.
  + apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl tcr_rev_loc); by rewrite /locations; fmap_solve.
- move=> s l v hl; apply: phase_put.
  + apply: (hf l hl tcr_rev_loc); by rewrite /locations; fmap_solve.
  + apply: (hf l hl (tcr_pp_loc T)); by rewrite /locations; fmap_solve.
  + apply: (hf l hl hit_loc); by rewrite /locations; fmap_solve.
- move=> o x ho s hs; apply: defer_oracle => // hr.
  exact: (hs hr).1.
- move=> o x ho; exact: phase_oracle.
- exact: vc.
- exact: hi.
Qed.
