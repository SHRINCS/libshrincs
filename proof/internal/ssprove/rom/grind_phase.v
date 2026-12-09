(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_phase

    Before revelation the deferred game has neither a seed nor a hit flag. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_semantics smtcr_seed_kernel smtcr_deferral
  grind grind_shadow grind_sticky grind_semantics grind_deferral smtcr_phase
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_semantics grind_deferral.
#[local] Open Scope package_scope.

Section Phase.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).

Lemma phase_query prp cap p t m : completed_preserves (phase_inv T)
    (query_body T Mb C anchor enc prp cap p false t m).
Proof.
apply: query_preserves; first exact: completed_ret_preserves.
- exact: phase_row.
all: by move=> h v hi; apply: phase_put hi.
Qed.

Lemma phase_after_inv {A : choiceType} (c : raw_code A)
    (vc : ValidCode (phase_locations T Mb) [interface] c) h :
  get_heap h tcr_rev_loc = true -> forall out,
  out \in dinsupp (completed_run c h) -> phase_inv T out.2.
Proof.
move=> hr out ho.
have hl l : fhas (phase_locations T Mb) l -> tcr_rev_loc.1 != l.1.
{ move=> hh; fmap_invert hh; by []. }
have he := completed_frame_get (phase_locations T Mb) tcr_rev_loc true hl c vc h hr out ho.
by rewrite /phase_inv he.
Qed.

Lemma phase_eval t m : completed_preserves (phase_inv T)
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then eval_after T t m else read_row T false (t, m)).
Proof.
move=> h hi out; rewrite completed_assert.
case: (~~ C t); last by move=> /in_dunit ->.
cbn [completed_run].
case hr: (get_heap h tcr_rev_loc).
- exact: (phase_after_inv _ (grind_deferral.eval_after_valid T Mb t m) h hr out).
- exact: (phase_row T (t, m) h hi out).
Qed.

Lemma phase_check q b j m ctr : completed_preserves (phase_inv T) (check_body T Mb decode C enc q b j m ctr).
Proof.
move=> h hi out; rewrite /check_body.
cbn [completed_run].
rewrite completed_assert.
case hr: (get_heap h tcr_rev_loc); last by move=> /in_dunit ->.
exact: (phase_after_inv _ (check_after_valid T Mb C enc decode q b j m ctr) h hr out).
Qed.

Context (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T)).

Lemma phase_hash q x : completed_preserves (phase_inv T) (hash_body T Mb decode q x).
Proof.
move=> h hi out; rewrite shadow_hash_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
have hs : phase_inv T (hash_heap T h x).
{ rewrite /hash_heap; apply: phase_put; try by [].
  by apply: phase_put hi. }
case hr: (get_heap h tcr_rev_loc); last exact: (phase_read T x _ hs out).
move=> ho; rewrite /phase_inv.
have he := shadow_paid_read_frame T Mb decode hN (hash_heap T h x) x out tcr_rev_loc
  erefl erefl ho.
by rewrite he /hash_heap; tcr_heap; rewrite hr.
Qed.

Lemma phase_reveal : completed_preserves (phase_inv T)
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp).
Proof.
move=> h hi out; rewrite (shadow_reveal_run T hPP).
case: (get_heap h (tcr_pp_loc T)) => [pp|].
- move=> /in_dunit -> /=; by rewrite /phase_inv /reveal_heap get_set_heap_eq.
- move=> /dinsupp_dlet [pp hp ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  by rewrite /phase_inv /reveal_heap get_set_heap_eq.
Qed.

Lemma phase_oracle prp cap p q b o x : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (phase_inv T) (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: phase_query.
- case: x; exact: phase_reveal.
- case: x => j [m ctr]; exact: phase_check.
- case: x => t m; exact: phase_eval.
- exact: phase_hash.
Qed.

End Phase.
