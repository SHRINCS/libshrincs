(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.deferral

    Deferring the hidden seed through a complete adaptive execution.
    Before reveal, SCHECK aborts without touching the seed. Afterwards
    it preserves the reveal flag even on quota exhaustion. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_semantics smtcr_seed_kernel
  grind grind_shadow grind_search
  completion completed_invariant completed_kernel.
From Shrincs.internal.ssprove.rom Require Import smtcr_phase grind_phase grind_deferral.
From Shrincs.internal.ssprove.suf.grind Require Import shadow sticky.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow.
Import strong_shadow.
#[local] Open Scope package_scope.

Section Deferral.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)).

Lemma defer_query prp cap p h t m :
  (\dlet_(s <- defer_seed T h)
    completed_run (query_body T Mb C anchor enc prp cap p false t m) s) =
  lift_heap (defer_seed T)
    (completed_run (query_body T Mb C anchor enc prp cap p false t m) h).
Proof.
rewrite /query_body.
apply: completed_kernel_assert.
apply: completed_kernel_get; first by apply: defer_get.
move=> r s.
apply: completed_kernel_assert.
apply: completed_kernel_get; first by apply: defer_get.
move=> tws s'.
apply: completed_kernel_assert.
apply: completed_kernel_assert.
apply: completed_kernel_put; first by apply: defer_put.
cbn [bind].
apply: completed_kernel_bind; first exact: defer_search.
move=> [[y i]|] s'''; last by rewrite /lift_heap /= dlet_unit_ext dmarginE.
apply: completed_kernel_get; first by apply: defer_get.
move=> tgts s''''.
apply: completed_kernel_put; first by apply: defer_put.
apply: completed_kernel_get; first by apply: defer_get.
move=> targets s'''''.
apply: completed_kernel_put; first by apply: defer_put.
by rewrite /lift_heap /= dlet_unit_ext dmarginE.
Qed.

Lemma check_revealed q b j m ctr :
  completed_preserves (fun h => get_heap h tcr_rev_loc = true)
    (check_body T Mb decode C enc q b j m ctr).
Proof.
apply: check_preserves.
- eapply completed_frame_get with (L := [fmap count_loc]).
  + move=> l hl; fmap_invert hl; by [].
  + exact: rom_charge_valid.
- move=> x.
  eapply completed_frame_get with (L := [fmap map_loc T]).
  + move=> l hl; fmap_invert hl; by [].
  + exact: rom_read_valid.
- by move=> x y h hr out /= /in_dunit -> /=; rewrite get_set_heap_neq.
Qed.

Lemma defer_check q b h j m ctr :
  (\dlet_(s <- defer_seed T h)
     completed_run (check_body T Mb decode C enc q b j m ctr) s) =
  lift_heap (defer_seed T)
    (completed_run (check_body T Mb decode C enc q b j m ctr) h).
Proof.
case hr: (get_heap h tcr_rev_loc).
- exact: (defer_after T _ h hr (check_revealed q b j m ctr h hr)).
- rewrite /check_body.
  cbn [completed_run].
  rewrite completed_assert hr /lift_heap dlet_unit_ext dmarginE.
  apply: distr_ext => z.
  apply: eq_in_dlet => // s hs z'.
  by rewrite completed_assert (defer_get T h tcr_rev_loc erefl s hs) hr.
Qed.

Lemma phase_check q b j m ctr :
  completed_preserves (phase_inv T) (check_body T Mb decode C enc q b j m ctr).
Proof.
move=> h hi out.
case hr: (get_heap h tcr_rev_loc).
- move=> ho; by rewrite /phase_inv (check_revealed q b j m ctr h hr out ho).
- rewrite /check_body.
  cbn [completed_run].
  by rewrite completed_assert hr => /in_dunit ->.
Qed.

Lemma phase_query prp cap p t m : completed_preserves (phase_inv T)
    (query_body T Mb C anchor enc prp cap p false t m).
Proof.
apply: query_preserves; first exact: completed_ret_preserves.
- exact: phase_row.
all: by move=> h v hi; apply: phase_put hi.
Qed.

Context (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T)).

Lemma phase_oracle prp cap p q b o x : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (phase_inv T)
    (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: phase_query.
- case: x; exact: grind_phase.phase_reveal.
- case: x => j [m ctr]; exact: phase_check.
- case: x => t m; exact: grind_phase.phase_eval.
- exact: grind_phase.phase_hash.
Qed.

Lemma defer_oracle prp cap p q b o x h : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  (get_heap h tcr_rev_loc = false -> get_heap h (tcr_pp_loc T) = None) ->
  (\dlet_(s <- defer_seed T h)
    completed_run
      (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x) s) =
  lift_heap (defer_seed T)
    (completed_run
      (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x) h).
Proof.
move=> ho hp; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: defer_query.
- case: x; exact: grind_deferral.defer_reveal.
- case: x => j [m ctr]; exact: defer_check.
- case: x => t m; exact: grind_deferral.defer_eval.
- exact: defer_hash.
Qed.

End Deferral.

Lemma defer_adaptive (T : thf) (Mb : choice_type)
    (C : th_T T -> bool) (anchor : th_T T -> th_T T)
    (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
    (decode : row_input T -> option (th_T T * row_input T)) prp cap p q b
    (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T))
    (L : Locations) (sep : fseparate L (locations T Mb))
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) c) h :
  phase_inv T h ->
  (\dlet_(s <- defer_seed T h)
    completed_run
      (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false b)) s) =
  lift_heap (defer_seed T)
    (completed_run
      (code_link c (shadow_game T Mb decode C anchor enc prp cap p q false b)) h).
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
