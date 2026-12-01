(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_sticky

    A selected seed and the bad event persist, including on refused calls. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Lemma completed_ret_preserves (P : heap -> Prop) {A : choice_type} (a : A) :
  completed_preserves P (ret a).
Proof. by move=> h hp out /= /in_dunit ->. Qed.

Lemma completed_get_preserves (P : heap -> Prop) {A : choice_type}
    (l : Location) (k : l -> raw_code A) :
  (forall v, completed_preserves P (k v)) -> completed_preserves P (getr l k).
Proof. by move=> hk h hp out; apply: hk. Qed.

Lemma completed_put_preserves (P : heap -> Prop) {A : choice_type}
    (l : Location) (v : l) (c : raw_code A) :
  (forall h, P h -> P (set_heap h l v)) -> completed_preserves P c ->
  completed_preserves P (putr l v c).
Proof. by move=> hw hc h hp out; apply: hc; apply: hw. Qed.

Lemma completed_assert_preserves (P : heap -> Prop) {A : choice_type}
    b (c : raw_code A) : completed_preserves P c ->
  completed_preserves P (#assert b ;; c).
Proof.
move=> hc h hp out; rewrite completed_assert.
by case: b; [apply: hc | move=> /in_dunit ->].
Qed.

Section Sticky.
Context (T : thf).

Definition protected (s h : heap) : Prop :=
  (forall pp, get_heap s (tcr_pp_loc T) = Some pp ->
    get_heap h (tcr_pp_loc T) = Some pp) /\ (bad T s -> bad T h).

Lemma protected_refl h : protected h h.
Proof. by split. Qed.

Lemma protected_put s h l v :
  l.1 != (tcr_pp_loc T).1 -> l.1 != (seeds_loc T).1 -> l.1 != hit_loc.1 ->
  protected s h -> protected s (set_heap h l v).
Proof.
move=> hp hs hb [hseed hbad].
split.
- by rewrite get_set_heap_neq // eq_sym.
- by rewrite bad_put.
Qed.

Lemma protected_seed s h pp : get_heap h (tcr_pp_loc T) = None ->
  protected s h -> protected s (set_heap h (tcr_pp_loc T) (Some pp)).
Proof.
move=> hn [hseed hbad]; split.
- move=> pp' hp; by move: (hseed pp' hp); rewrite hn.
- move=> hs; have hb := hbad hs.
  move: hb; rewrite /bad hn orbF.
  by rewrite get_set_heap_neq // get_set_heap_eq => ->.
Qed.

Lemma protected_seeds s h ss :
  {subset get_heap h (seeds_loc T) <= ss} ->
  protected s h -> protected s (set_heap h (seeds_loc T) ss).
Proof.
move=> hss [hseed hbad]; split.
- by rewrite get_set_heap_neq.
- move=> hs; have hb := hbad hs.
  move: hb; rewrite /bad get_set_heap_neq // get_set_heap_neq // get_set_heap_eq.
  case: (get_heap h hit_loc) => //=.
  case: (get_heap h (tcr_pp_loc T)) => [pp|] //.
  exact: hss.
Qed.

Lemma protected_hit s h (b : bool) : (get_heap h hit_loc -> b) ->
  protected s h -> protected s (set_heap h hit_loc b).
Proof.
move=> hm [hseed hbad]; split.
- by rewrite get_set_heap_neq.
- move=> hs; exact: bad_hit_mono hm (hbad hs).
Qed.

Lemma protected_seed_code s : completed_preserves (protected s) (get_pp T).
Proof.
move=> h hp out; rewrite /get_pp /=.
case hn: (get_heap h (tcr_pp_loc T)) => [pp|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[pp ho]]; first exact: hp.
move: ho => /in_dunit -> /=.
exact: protected_seed hn hp.
Qed.

Lemma protected_read_code s x : completed_preserves (protected s) (read_hash T x).
Proof.
move=> h hp out; rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|]; first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[y ho]]; first exact: hp.
move: ho => /in_dunit -> /=.
by apply: protected_put hp.
Qed.

Lemma protected_row_code s real x :
  completed_preserves (protected s) (read_row T real x).
Proof.
case: real; rewrite /read_row.
- apply: completed_preserves_bind (protected_seed_code s) _.
  move=> pp; exact: protected_read_code.
- move=> h hp out /=.
  case: (getm (row_table T (get_heap h (row_loc T))) x) => [y|];
    first by move=> /in_dunit ->.
  move=> /completed_dist_support [->|[y ho]]; first exact: hp.
  move: ho => /in_dunit -> /=.
  by apply: protected_put hp.
Qed.

Lemma protected_mark_code s x y : completed_preserves (protected s) (mark T x y).
Proof.
move=> h hp out /= /in_dunit -> /=.
apply: protected_hit hp.
by move=> ->.
Qed.

Lemma protected_flush_code s real pp :
  completed_preserves (protected s) (flush T real pp).
Proof.
case: real => h hp out /= /in_dunit -> /=; first exact: hp.
by apply: protected_put; [done | done | done | apply: protected_put hp].
Qed.

Lemma protected_charge_code s q :
  completed_preserves (protected s) (rom_charge 4101 q).
Proof.
move=> h hp out; rewrite /rom_charge /= completed_assert.
case: (get_heap h count_loc < q)%nat; move=> /in_dunit -> /=; last exact: hp.
by apply: protected_put hp.
Qed.

Lemma protected_query_code s C p real t m :
  completed_preserves (protected s) (query_body T C p real t m).
Proof.
rewrite /query_body.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tws.
apply: completed_assert_preserves.
apply: completed_assert_preserves.
apply: completed_get_preserves => tgts.
apply: completed_put_preserves; first by move=> h hp; apply: protected_put hp.
apply: completed_put_preserves; first by move=> h hp; apply: protected_put hp.
apply: completed_preserves_bind (protected_row_code s real (t, m)) _.
move=> y.
apply: completed_get_preserves => targets.
apply: completed_put_preserves; first by move=> h hp; apply: protected_put hp.
exact: completed_ret_preserves.
Qed.

Lemma protected_reveal_code s real : completed_preserves (protected s)
    (pp ← get_pp T ;; flush T real pp ;; #put tcr_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind (protected_seed_code s) _ => pp.
apply: completed_preserves_bind (protected_flush_code s real pp) _ => u.
apply: completed_put_preserves; first by move=> h hp; apply: protected_put hp.
exact: completed_ret_preserves.
Qed.

Lemma protected_check_code s q b j m :
  completed_preserves (protected s) (check_body T q b j m).
Proof.
rewrite /check_body.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tgts.
case: (getm tgts j) => [[t m0]|]; last exact: completed_ret_preserves.
apply: completed_preserves_bind (protected_charge_code s q) _ => u.
apply: completed_preserves_bind (protected_seed_code s) _ => pp.
apply: completed_preserves_bind (protected_read_code s ((pp, t), m)) _ => y.
apply: completed_preserves_bind (protected_mark_code s ((pp, t), m) y) _ => u'.
apply: completed_preserves_bind (protected_read_code s ((pp, t), m0)) _ => y0.
exact: completed_ret_preserves.
Qed.

Lemma protected_eval_code s C real t m : completed_preserves (protected s)
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then pp ← get_pp T ;; read_hash T ((pp, t), m)
      else read_row T real (t, m)).
Proof.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
case: r; last exact: protected_row_code.
apply: completed_preserves_bind (protected_seed_code s) _ => pp.
exact: protected_read_code.
Qed.

Lemma protected_hash_code s q x : completed_preserves (protected s) (hash_body T q x).
Proof.
rewrite /hash_body.
apply: completed_preserves_bind (protected_charge_code s q) _ => u.
move=> h hp out.
cbn [completed_run].
set r := get_heap h tcr_rev_loc.
have hs : protected s (set_heap h (seeds_loc T)
    (if r then get_heap h (seeds_loc T) else x.1.1 :: get_heap h (seeds_loc T))).
{ apply: protected_seeds hp.
  case: r => pp hm //.
  by rewrite in_cons hm orbT. }
apply: (completed_preserves_bind _ _ _ (protected_read_code s x) _ _ hs out).
move=> y.
apply: completed_preserves_bind; last by move=> u'; apply: completed_ret_preserves.
clear hs; case: r; [exact: protected_mark_code | exact: completed_ret_preserves].
Qed.

Lemma protected_oracle s C p q real b o x : fhas (I_SMTCR_rom T) o ->
  completed_preserves (protected s)
    (resolve (shadow_game T C p q real b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: protected_query_code.
- case: x; exact: protected_reveal_code.
- case: x => j m; exact: protected_check_code.
- case: x => t m; exact: protected_eval_code.
- exact: protected_hash_code.
Qed.

Lemma shadow_oracle_bad C p q real b o x : fhas (I_SMTCR_rom T) o ->
  completed_preserves (fun h => is_true (bad T h))
    (resolve (shadow_game T C p q real b) o x).
Proof.
move=> ho h hb out hout.
have [_ hm] := protected_oracle h C p q real b o x ho h (protected_refl h) out hout.
exact: hm hb.
Qed.

Lemma shadow_oracle_seed C p q real b o x pp : fhas (I_SMTCR_rom T) o ->
  completed_preserves (fun h => get_heap h (tcr_pp_loc T) = Some pp)
    (resolve (shadow_game T C p q real b) o x).
Proof.
move=> ho h hp out hout.
have [hm _] := protected_oracle h C p q real b o x ho h (protected_refl h) out hout.
exact: hm pp hp.
Qed.

End Sticky.
