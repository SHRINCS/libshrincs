(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_shadow_invariant

    The ideal shadow game reserves every hidden plant and logs every
    class-table entry. Hidden hits persist through all oracle calls,
    including calls that abort before returning an answer. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_coupling
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow.
#[local] Open Scope package_scope.

Lemma completed_dist_preserves {A : choice_type} (d : dist A) (P : heap -> Prop) :
  completed_preserves P d.
Proof.
move=> h hh out ho.
by rewrite (completed_stateless_state d (prog_valid d) h out ho).
Qed.

Section Invariant.
Context (T : thf).

Lemma completed_get_pp_frame (P : heap -> Prop) :
  (forall h pp, P h -> P (set_heap h (ud_pp_loc T) (Some pp))) ->
  completed_preserves P (get_pp T).
Proof.
move=> hw h hh out.
rewrite /get_pp /=.
case: (get_heap h (ud_pp_loc T)) => [pp|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[pp hp]]; first exact: hh.
  move: hp => /in_dunit -> /=.
  exact: hw.
Qed.

Lemma shadow_get_pp_inv C : completed_preserves (shadow_inv T C) (get_pp T).
Proof.
apply: completed_get_pp_frame => h pp hi.
apply: shadow_inv_put => //.
Qed.

Lemma shadow_read_inv C x h :
  shadow_inv T C h ->
  (C x.1.2 -> project_input T x \in get_heap h (queries_loc T)) ->
  forall out, out \in dinsupp (completed_run (read_hash T x) h) ->
  shadow_inv T C out.2.
Proof.
move=> hi hx out.
rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y hy]]; first exact: hi.
  move: hy => /in_dunit -> /=.
  exact: shadow_inv_map.
Qed.

Lemma shadow_query_inv C p t :
  completed_preserves (shadow_inv T C) (query_body T C p false t).
Proof.
move=> h hi out.
rewrite /query_body !completed_assert.
case hc: (C t); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case: (~~ get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite !completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat; last by move=> /in_dunit ->.
case: (t \notin get_heap h (ud_tws_loc T)); last by move=> /in_dunit ->.
cbn [completed_run].
set s := set_heap h (ud_tws_loc T) (rcons (get_heap h (ud_tws_loc T)) t).
have hs : shadow_inv T C s := shadow_inv_reserve T C h t hi.
have ht : t \in get_heap s (ud_tws_loc T).
{ by rewrite /s get_set_heap_eq mem_rcons inE eqxx. }
have hp : completed_preserves
    (fun s => shadow_inv T C s /\ t \in get_heap s (ud_tws_loc T)) (get_pp T).
{ apply: completed_get_pp_frame => s' pp [hs' ht'].
  split.
  - apply: shadow_inv_put => //.
  - by rewrite get_set_heap_neq. }
rewrite completed_run_bind => /dinsupp_dlet [[[pp|] s'] hpp ho].
- have [hs' ht'] := hp s (conj hs ht) (Some pp, s') hpp.
  move: ho; rewrite -in_dinsupp => /completed_dist_support [->|[x hx]];
    first exact: hs'.
  move: hx => /completed_dist_support [->|[y hy]]; first exact: hs'.
  move: hy => /in_dunit -> /=.
  apply: (shadow_inv_plant T C) => //.
- have [hs' _] := hp s (conj hs ht) (None, s') hpp.
  by move: ho; rewrite -in_dinsupp => /in_dunit ->.
Qed.

Lemma shadow_reveal_inv C :
  completed_preserves (shadow_inv T C)
    (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind (shadow_get_pp_inv C) _.
move=> pp h hi out /= /in_dunit -> /=.
apply: shadow_inv_put => //.
Qed.

Lemma shadow_eval_inv C t m :
  completed_preserves (shadow_inv T C)
    (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)).
Proof.
move=> h hi out.
rewrite completed_assert.
case hc: (C t) => /=; first by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ (shadow_get_pp_inv C) _ h hi out).
move=> pp h' hi' out'.
apply: (shadow_read_inv C) => //.
by rewrite /= hc.
Qed.

Lemma shadow_hash_inv C q x :
  completed_preserves (shadow_inv T C) (hash_body T C q x).
Proof.
move=> h hi out.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
set s := set_heap h count_loc (get_heap h count_loc).+1.
have hs : shadow_inv T C s by apply: shadow_inv_put => //.
case hc: (C x.1.2).
- apply: shadow_read_inv.
  + exact: shadow_inv_query.
  + by rewrite get_set_heap_eq in_cons eqxx.
- apply: shadow_read_inv; last by rewrite hc.
  by rewrite /shadow_inv get_set_heap_eq !get_set_heap_neq.
Qed.

Lemma shadow_ideal_inv C p q (o : opsig) (x : src o) :
  fhas (I_SMUD_rom T) o ->
  completed_preserves (shadow_inv T C)
    (resolve (shadow_game T C p q false) o x).
Proof.
move=> ho.
fmap_invert ho.
- rewrite shadow_query_resolve.
  exact: shadow_query_inv.
- case: x.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_reveal_inv.
- case: x => t m.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_eval_inv.
- rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_hash_inv.
Qed.

Lemma shadow_get_pp_bad :
  completed_preserves (fun h => is_true (bad T h)) (get_pp T).
Proof.
apply: completed_get_pp_frame => h pp hb.
by rewrite bad_put.
Qed.

Lemma shadow_query_bad C p b t :
  completed_preserves (fun h => is_true (bad T h)) (query_body T C p b t).
Proof.
move=> h hb out.
rewrite /query_body !completed_assert.
case: (C t); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case: (~~ get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite !completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat; last by move=> /in_dunit ->.
case: (t \notin get_heap h (ud_tws_loc T)); last by move=> /in_dunit ->.
cbn [completed_run].
set s := set_heap h (ud_tws_loc T) (rcons (get_heap h (ud_tws_loc T)) t).
have hs : bad T s by rewrite /s bad_put.
apply: (completed_preserves_bind _ _ _ shadow_get_pp_bad _ s hs out).
move=> pp.
apply: completed_preserves_bind (completed_dist_preserves _ _) _.
move=> x.
apply: completed_preserves_bind.
- case: b; first exact: shadow_read_bad.
  exact: completed_dist_preserves.
- move=> y h' hb' out' /= /in_dunit -> /=.
  by rewrite bad_insert_plant hb' orbT.
Qed.

Lemma shadow_reveal_bad :
  completed_preserves (fun h => is_true (bad T h))
    (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind shadow_get_pp_bad _.
move=> pp h hb out /= /in_dunit -> /=.
by rewrite bad_put.
Qed.

Lemma shadow_eval_bad C t m :
  completed_preserves (fun h => is_true (bad T h))
    (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)).
Proof.
move=> h hb out.
rewrite completed_assert.
case: (~~ C t); last by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ shadow_get_pp_bad _ h hb out).
move=> pp.
exact: shadow_read_bad.
Qed.

Lemma shadow_hash_bad C q x :
  completed_preserves (fun h => is_true (bad T h)) (hash_body T C q x).
Proof.
move=> h hb out.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
apply: shadow_read_bad.
case: (C x.1.2).
- by rewrite bad_insert_query bad_put // hb orbT.
- by rewrite /bad get_set_heap_eq !get_set_heap_neq // -/(bad T h).
Qed.

Lemma shadow_oracle_bad C p q b (o : opsig) (x : src o) :
  fhas (I_SMUD_rom T) o ->
  completed_preserves (fun h => is_true (bad T h))
    (resolve (shadow_game T C p q b) o x).
Proof.
move=> ho.
fmap_invert ho.
- rewrite shadow_query_resolve.
  exact: shadow_query_bad.
- case: x.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_reveal_bad.
- case: x => t m.
  rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_eval_bad.
- rewrite /shadow_game /resolve /= coerce_kleisliE.
  exact: shadow_hash_bad.
Qed.

End Invariant.
