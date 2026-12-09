(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_seed

    The public grinding game has a seed whenever its reveal flag is set.
    This justifies commuting initialization past its aborting seed read. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_search smtcr_shadow smtcr_sticky smtcr_seed_kernel
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr stcrp_option_rom.
#[local] Open Scope package_scope.

Section Seed.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T).

Definition ready h : Prop := get_heap h tcr_rev_loc = true ->
  isSome (get_heap h (tcr_pp_loc T)).

Lemma ready_put h l v : l.1 != tcr_rev_loc.1 -> l.1 != (tcr_pp_loc T).1 ->
  ready h -> ready (set_heap h l v).
Proof. move=> hr hp; rewrite /ready !get_set_heap_neq //; by rewrite eq_sym. Qed.

Lemma ready_read x : completed_preserves ready (read_hash T x).
Proof.
move=> h hi out; rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hi.
move: ho => /in_dunit -> /=.
by apply: ready_put hi.
Qed.

Lemma ready_charge q : completed_preserves ready (rom_charge count_id q).
Proof.
move=> h hi out; rewrite /rom_charge /= completed_assert.
case: (get_heap h count_loc < q)%nat; move=> /in_dunit -> /=; last exact: hi.
by apply: ready_put hi.
Qed.

Lemma ready_seed : completed_preserves ready (get_pp T).
Proof.
move=> h hi out; rewrite /get_pp /=.
case: (get_heap h (tcr_pp_loc T)) => [pp|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[pp ho]]; first exact: hi.
move: ho => /in_dunit -> /=.
by rewrite /ready get_set_heap_eq.
Qed.

Lemma check_stable (P : heap -> Prop) q b j m ctr :
  completed_preserves P (rom_charge count_id q) ->
  (forall x, completed_preserves P (read_hash T x)) ->
  completed_preserves P (check_body T C Mb enc q b j m ctr).
Proof.
move=> hcharge hread.
rewrite /check_body /getSome.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => ppo.
case: ppo => [pp|]; last first.
{ move=> h hp out; rewrite probability.assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite probability.assertD_true.
cbn [bind].
apply: completed_get_preserves => tgts.
case: (getm tgts j) => [[t [m0 i0]]|]; last exact: completed_ret_preserves.
case: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (m != m0));
  last exact: completed_ret_preserves.
apply: completed_preserves_bind hcharge _ => u.
apply: completed_preserves_bind (hread _) _ => y.
apply: completed_preserves_bind (hread _) _ => y0.
exact: completed_ret_preserves.
Qed.

Lemma ready_query prp cap p t m : completed_preserves ready
    (query_body T C Mb anchor enc prp cap p t m).
Proof.
rewrite /query_body.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tws.
apply: completed_assert_preserves.
apply: completed_assert_preserves.
apply: completed_put_preserves; first by move=> h hi; apply: ready_put hi.
apply: completed_preserves_bind ready_seed _ => pp.
apply: completed_preserves_bind.
- apply: search_preserves => i hc; exact: ready_read.
- move=> [[y i]|]; last exact: completed_ret_preserves.
  apply: completed_get_preserves => tgts.
  apply: completed_put_preserves; first by move=> h hi; apply: ready_put hi.
  exact: completed_ret_preserves.
Qed.

Lemma ready_reveal : completed_preserves ready
    (pp ← get_pp T ;; #put tcr_rev_loc := true ;; ret pp).
Proof.
move=> h hi out; rewrite /get_pp.
cbn [bind completed_run].
case he: (get_heap h (tcr_pp_loc T)) => [pp|].
- move=> /in_dunit -> /=.
  by rewrite /ready get_set_heap_eq get_set_heap_neq // he.
- rewrite bind_assoc.
  move=> /completed_dist_support [->|[pp ho]]; first exact: hi.
  move: ho => /in_dunit -> /=.
  by rewrite /ready get_set_heap_eq get_set_heap_neq // get_set_heap_eq.
Qed.

Lemma ready_oracle prp cap p q b o x : fhas (I_STCRP_option_rom T Mb) o ->
  completed_preserves ready
    (resolve (STCRP_option_rom T C Mb anchor enc prp cap p q b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /STCRP_option_rom /resolve /= coerce_kleisliE.
- case: x => t m; exact: ready_query.
- case: x; exact: ready_reveal.
- case: x => j [m ctr]; apply: check_stable.
  + exact: ready_charge.
  + exact: ready_read.
- case: x => t m.
  apply: completed_assert_preserves.
  apply: completed_preserves_bind ready_seed _ => pp; exact: ready_read.
- apply: completed_preserves_bind (ready_charge q) _ => u; exact: ready_read.
Qed.
End Seed.
