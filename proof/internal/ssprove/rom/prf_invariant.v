(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.prf_invariant

    PRF transcript invariants and monotonicity of guessing the hidden
    key. Completed executions retain these facts even when an oracle or
    the adversary aborts. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle prf prf_shadow prf_state completion completed_invariant smud_shadow_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.prf prf_rom prf_shadow.
#[local] Open Scope package_scope.

Section Invariant.
Context (F : khf).

Lemma prf_read_preserves (P : heap -> Prop) x :
  (forall h y, P h ->
    P (set_heap h (map_loc F) (setm (get_heap h (map_loc F)) x y))) ->
  completed_preserves P (read_hash F x).
Proof.
move=> hp h hh out.
rewrite /read_hash /rom_read /=.
case: (getm _ x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y hy]]; first exact: hh.
  move: hy => /in_dunit -> /=.
  exact: hp.
Qed.

Lemma prf_key_preserves (P : heap -> Prop) :
  (forall h k, P h -> P (set_heap h (prf_k_loc F) (Some k))) ->
  completed_preserves P (get_key F).
Proof.
move=> hp h hh out.
rewrite /get_key /=.
case: (get_heap h (prf_k_loc F)) => [k|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[k hk]]; first exact: hh.
  move: hk => /in_dunit -> /=.
  exact: hp.
Qed.

Context (key : kh_K F).

Lemma prf_key_inv : completed_preserves (prf_inv F key) (get_key F).
Proof.
move=> h hi out.
have [hk _] := hi.
rewrite /get_key /= hk.
by move=> /in_dunit ->.
Qed.

Lemma prf_query_inv p m :
  completed_preserves (prf_inv F key) (query_body F p false m).
Proof.
move=> h hi out.
have [hk _] := hi.
rewrite /query_body /get_key.
cbn [bind completed_run].
rewrite completed_assert.
case: (_ < p)%nat; last by move=> /in_dunit ->.
rewrite completed_assert.
case: (m \notin _); last by move=> /in_dunit ->.
cbn [bind completed_run].
rewrite get_set_heap_neq // hk.
cbn [bind].
move=> /completed_dist_support [->|[y hy]].
- exact: prf_inv_reserve.
- move: hy => /in_dunit -> /=.
  apply: prf_inv_plant.
  + exact: prf_inv_reserve.
  + by rewrite get_set_heap_eq mem_rcons inE eqxx.
Qed.

Lemma prf_hash_inv q x :
  completed_preserves (prf_inv F key) (hash_body F q x).
Proof.
move=> h hi out.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case: (_ < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
rewrite /read_hash /rom_read.
cbn [bind completed_run].
set s := set_heap (set_heap h (rom_count_loc 4101)
  (get_heap h (rom_count_loc 4101)).+1) (queries_loc F) _.
have hs : prf_inv F key s.
{ apply: prf_inv_query.
  exact: prf_inv_put hi. }
have hx : x.1 \in get_heap s (queries_loc F).
{ by rewrite /s get_set_heap_eq in_cons eqxx. }
case: (getm (get_heap s (map_loc F)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y hy]]; first exact: hs.
  move: hy => /in_dunit -> /=.
  exact: prf_inv_map.
Qed.

Lemma prf_ideal_inv p q (o : opsig) (x : src o) :
  fhas (I_PRF_rom F) o ->
  completed_preserves (prf_inv F key)
    (resolve (prf_shadow_game F p q false) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite shadow_query_resolve. exact: prf_query_inv.
- rewrite shadow_hash_resolve. exact: prf_hash_inv.
Qed.

Lemma prf_key_bad :
  completed_preserves (fun h => is_true (prf_bad F key h)) (get_key F).
Proof.
apply: prf_key_preserves => h k hb.
by rewrite prf_bad_put.
Qed.

Lemma prf_read_bad x :
  completed_preserves (fun h => is_true (prf_bad F key h)) (read_hash F x).
Proof.
apply: prf_read_preserves => h y hb.
by rewrite prf_bad_put.
Qed.

Lemma prf_query_bad p b m :
  completed_preserves (fun h => is_true (prf_bad F key h)) (query_body F p b m).
Proof.
move=> h hb out.
rewrite /query_body.
cbn [bind completed_run].
rewrite completed_assert.
case: (_ < p)%nat; last by move=> /in_dunit ->.
rewrite completed_assert.
case: (m \notin _); last by move=> /in_dunit ->.
cbn [bind completed_run].
set s := set_heap h (prf_qs_loc F) _.
have hs : prf_bad F key s by rewrite /s prf_bad_put.
apply: (completed_preserves_bind _ _ _ prf_key_bad _ s hs out).
move=> k.
apply: completed_preserves_bind.
- case: b; first exact: prf_read_bad.
  exact: completed_dist_preserves.
- move=> y h' hb' out' /= /in_dunit -> /=.
  by rewrite prf_bad_put.
Qed.

Lemma prf_hash_bad q x :
  completed_preserves (fun h => is_true (prf_bad F key h)) (hash_body F q x).
Proof.
move=> h hb out.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case: (_ < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
apply: prf_read_bad.
by rewrite /prf_bad get_set_heap_eq in_cons get_set_heap_neq // -/(prf_bad F key h) hb orbT.
Qed.

Lemma prf_oracle_bad p q b (o : opsig) (x : src o) :
  fhas (I_PRF_rom F) o ->
  completed_preserves (fun h => is_true (prf_bad F key h))
    (resolve (prf_shadow_game F p q b) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite shadow_query_resolve. exact: prf_query_bad.
- rewrite shadow_hash_resolve. exact: prf_hash_bad.
Qed.

End Invariant.
