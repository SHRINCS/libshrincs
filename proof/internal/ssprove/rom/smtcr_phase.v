(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_phase

    Before revelation the deferred game has neither a seed nor a hit flag. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_semantics smtcr_seed_kernel smtcr_deferral
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Phase.
Context (T : thf).

Definition phase_inv h : Prop := get_heap h tcr_rev_loc = false ->
  get_heap h (tcr_pp_loc T) = None /\ get_heap h hit_loc = false.

Lemma phase_put h l v : l.1 != tcr_rev_loc.1 ->
  l.1 != (tcr_pp_loc T).1 -> l.1 != hit_loc.1 ->
  phase_inv h -> phase_inv (set_heap h l v).
Proof. move=> hr hp hb; rewrite /phase_inv !get_set_heap_neq //; by rewrite eq_sym. Qed.

Lemma phase_read x : completed_preserves phase_inv (read_hash T x).
Proof.
move=> h hi out; rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hi.
move: ho => /in_dunit -> /=.
by apply: phase_put hi.
Qed.

Lemma phase_row x : completed_preserves phase_inv (read_row T false x).
Proof.
move=> h hi out; rewrite /read_row /=.
case: (getm (row_table T (get_heap h (row_loc T))) x) => [y|];
  first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hi.
move: ho => /in_dunit -> /=.
by apply: phase_put hi.
Qed.

Lemma phase_query C p t m : completed_preserves phase_inv (query_body T C p false t m).
Proof.
rewrite /query_body.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tws.
apply: completed_assert_preserves.
apply: completed_assert_preserves.
apply: completed_get_preserves => tgts.
apply: completed_put_preserves; first by move=> h hi; apply: phase_put hi.
apply: completed_put_preserves; first by move=> h hi; apply: phase_put hi.
apply: completed_preserves_bind (phase_row (t, m)) _ => y.
apply: completed_get_preserves => targets.
apply: completed_put_preserves; first by move=> h hi; apply: phase_put hi.
exact: completed_ret_preserves.
Qed.

Lemma phase_after_inv {A : choiceType} (c : raw_code A)
    (vc : ValidCode (phase_locations T) [interface] c) h :
  get_heap h tcr_rev_loc = true -> forall out,
  out \in dinsupp (completed_run c h) -> phase_inv out.2.
Proof.
move=> hr out ho.
have hl l : fhas (phase_locations T) l -> tcr_rev_loc.1 != l.1.
{ move=> hh; fmap_invert hh; by []. }
have he := completed_frame_get (phase_locations T) tcr_rev_loc true hl c vc h hr out ho.
by rewrite /phase_inv he.
Qed.

Lemma phase_eval C t m : completed_preserves phase_inv
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then eval_after T t m else read_row T false (t, m)).
Proof.
move=> h hi out; rewrite completed_assert.
case: (~~ C t); last by move=> /in_dunit ->.
cbn [completed_run].
case hr: (get_heap h tcr_rev_loc).
- exact: (phase_after_inv _ (eval_after_valid T t m) h hr out).
- exact: (phase_row (t, m) h hi out).
Qed.

Lemma phase_check q b j m : completed_preserves phase_inv (check_body T q b j m).
Proof.
move=> h hi out; rewrite /check_body.
cbn [completed_run].
rewrite completed_assert.
case hr: (get_heap h tcr_rev_loc); last by move=> /in_dunit ->.
exact: (phase_after_inv _ (check_after_valid T q b j m) h hr out).
Qed.

Context (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T)).

Lemma phase_hash q x : completed_preserves phase_inv (hash_body T q x).
Proof.
move=> h hi out; rewrite shadow_hash_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
have hs : phase_inv (hash_heap T h x).
{ rewrite /hash_heap; apply: phase_put; try by [].
  by apply: phase_put hi. }
case hr: (get_heap h tcr_rev_loc); last exact: (phase_read x _ hs out).
move=> ho; rewrite /phase_inv.
have he := shadow_paid_read_frame T hN (hash_heap T h x) x out tcr_rev_loc
  erefl erefl ho.
by rewrite he /hash_heap; tcr_heap; rewrite hr.
Qed.

Lemma phase_reveal : completed_preserves phase_inv
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp).
Proof.
move=> h hi out; rewrite (shadow_reveal_run T hPP).
case: (get_heap h (tcr_pp_loc T)) => [pp|].
- move=> /in_dunit -> /=; by rewrite /phase_inv /reveal_heap get_set_heap_eq.
- move=> /dinsupp_dlet [pp hp ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  by rewrite /phase_inv /reveal_heap get_set_heap_eq.
Qed.

Lemma phase_oracle C p q b o x : fhas (I_SMTCR_rom T) o ->
  completed_preserves phase_inv (resolve (shadow_game T C p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: phase_query.
- case: x; exact: phase_reveal.
- case: x => j m; exact: phase_check.
- case: x => t m; exact: phase_eval.
- exact: phase_hash.
Qed.

End Phase.
