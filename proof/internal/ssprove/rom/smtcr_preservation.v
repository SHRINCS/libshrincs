(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_preservation

    The target and collision invariant survives completed shadow calls,
    including refusal at a phase or budget guard. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_post
  smtcr_semantics smtcr_check completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Section Preservation.
Context (T : thf) (C : th_T T -> bool).
Context (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T)).

Lemma shadow_read_inv h x out : state_inv T C h ->
  (if get_heap h tcr_rev_loc then
    forall y, collision T (get_heap h (tcr_pp_loc T))
      (get_heap h (targets_loc T)) x y = false
   else x.1.1 \in get_heap h (seeds_loc T)) ->
  out \in dinsupp (completed_run (read_hash T x) h) -> state_inv T C out.2.
Proof.
move=> hi hs.
rewrite /read_hash /rom_read /=.
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y ho]]; first exact: hi.
  move: ho => /in_dunit -> /=.
  case hr: (get_heap h tcr_rev_loc) in hs.
  + apply: (state_inv_post_table T C h x y hi hr he).
    by move=> _; exact: hs.
  + exact: (state_inv_pre_table T C h x y hi hr hs).
Qed.

Lemma shadow_query_inv p t m :
  completed_preserves (state_inv T C) (query_body T C p false t m).
Proof.
move=> h hi out.
case hc: (C t); last first.
{ rewrite /query_body completed_assert hc => /in_dunit ->.
  exact: hi. }
case hr: (get_heap h tcr_rev_loc); first last.
2: rewrite /query_body completed_assert hc /= hr completed_assert /=
  => /in_dunit ->; exact: hi.
case hp: (size (get_heap h (tcr_tws_loc T)) < p)%nat; last first.
{ rewrite /query_body completed_assert hc /= hr completed_assert /=
    completed_assert hp => /in_dunit ->.
  exact: hi. }
case ht: (t \notin get_heap h (tcr_tws_loc T)); last first.
{ rewrite /query_body completed_assert hc /= hr completed_assert /=
    completed_assert hp completed_assert ht => /in_dunit ->.
  exact: hi. }
rewrite (shadow_query_run T C hN p h t m hi hc hr hp ht).
move=> /dinsupp_dlet [y hy ho].
move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
exact: state_inv_query hi hc hr ht.
Qed.

Lemma shadow_reveal_inv : completed_preserves (state_inv T C)
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp).
Proof.
move=> h hi out.
rewrite (shadow_reveal_run T hPP).
case hp: (get_heap h (tcr_pp_loc T)) => [pp|].
- move=> /in_dunit -> /=.
  exact: state_inv_reveal hi hp.
- have hr : get_heap h tcr_rev_loc = false.
  { case hr: (get_heap h tcr_rev_loc) => //.
    by move: (phase_seed T C h hi hr); rewrite hp. }
  move=> /dinsupp_dlet [pp hpp ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  apply: state_inv_reveal.
  + exact: state_inv_pre_seed hi hr.
  + exact: get_set_heap_eq.
Qed.

Lemma shadow_eval_inv t m : completed_preserves (state_inv T C)
    (#assert ~~ (C t) ;;
      revealed ← get tcr_rev_loc ;;
      if revealed then pp ← get_pp T ;; read_hash T ((pp, t), m)
      else read_row T false (t, m)).
Proof.
move=> h hi out.
rewrite completed_assert.
case hc: (C t) => /=; first by move=> /in_dunit ->.
case hr: (get_heap h tcr_rev_loc).
- have hp := phase_seed T C h hi hr.
  case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hp; last by [].
  rewrite /get_pp.
  cbn [bind completed_run].
  rewrite he.
  apply: (shadow_read_inv h ((pp, t), m) out hi).
  rewrite hr.
  move=> y; apply: (collision_outside T C h ((pp, t), m) y hi).
  by rewrite hc.
- rewrite /read_row /=.
  case: (getm (row_table T (get_heap h (row_loc T))) (t, m)) => [y|].
  + by move=> /in_dunit ->.
  + move=> /completed_dist_support [->|[y ho]]; first exact: hi.
    move: ho => /in_dunit -> /=.
    apply: state_inv_pre_row hi _ hr.
    by rewrite hc.
Qed.

Lemma state_inv_seeds_same h : state_inv T C h ->
  state_inv T C (set_heap h (seeds_loc T) (get_heap h (seeds_loc T))).
Proof.
move=> [hres hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad; tcr_heap; eauto.
Qed.

Lemma hash_heap_inv h x : state_inv T C h -> state_inv T C (hash_heap T h x).
Proof.
move=> hi.
have hi' := state_inv_count T C h (get_heap h count_loc).+1 hi.
rewrite /hash_heap.
case hr: (get_heap h tcr_rev_loc).
- have he : get_heap (set_heap h count_loc (get_heap h count_loc).+1)
      (seeds_loc T) = get_heap h (seeds_loc T) by rewrite get_set_heap_neq.
  rewrite -he.
  exact: (state_inv_seeds_same _ hi').
- apply: (state_inv_pre_seeds T C _ _ hi').
  + by rewrite get_set_heap_neq.
  + move=> pp; rewrite get_set_heap_neq //.
    by move=> hs; rewrite in_cons hs orbT.
Qed.

Lemma shadow_hash_inv q x : completed_preserves (state_inv T C) (hash_body T q x).
Proof.
move=> h hi out.
rewrite shadow_hash_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
have hi' := hash_heap_inv h x hi.
case hr: (get_heap h tcr_rev_loc).
- apply: (shadow_paid_read_inv T C hN _ x out hi').
  by rewrite /hash_heap !get_set_heap_neq.
- apply: (shadow_read_inv _ x out hi').
  rewrite /hash_heap get_set_heap_neq // get_set_heap_neq // hr get_set_heap_eq.
  by rewrite in_cons eqxx.
Qed.

Lemma shadow_check_inv q b j m :
  completed_preserves (state_inv T C) (check_body T q b j m).
Proof.
move=> h hi out.
rewrite /check_body.
cbn [completed_run].
rewrite completed_assert.
case hr: (get_heap h tcr_rev_loc); last by move=> /in_dunit ->.
cbn [completed_run].
case ht: (getm (get_heap h (tcr_tgts_loc T)) j) => [[t m0]|]; last by move=> /in_dunit ->.
rewrite /rom_charge.
cbn [bind completed_run].
case hq: (get_heap h count_loc < q)%nat; last by
  rewrite probability.assertD_false completed_bind_fail => /in_dunit ->.
rewrite probability.assertD_true.
cbn [bind completed_run].
have hi' := state_inv_count T C h (get_heap h count_loc).+1 hi.
have [y0 hy0] := record_target T C h hi j t m0 ht.
have hs := phase_seed T C h hi hr.
case hp: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
rewrite /get_pp.
cbn [bind completed_run].
tcr_heap.
rewrite hp.
rewrite (shadow_check_tail T C hN _ pp t m0 y0 m b hi'); try by tcr_heap.
move=> /dinsupp_dlet [[[y|] s] hy ho]; move: ho;
  rewrite -in_dinsupp => /in_dunit -> /=.
all: apply: (shadow_paid_read_inv T C hN _ ((pp, t), m) _ hi' _ hy).
all: by rewrite get_set_heap_neq.
Qed.

Lemma shadow_oracle_inv p q b o x : fhas (I_SMTCR_rom T) o ->
  completed_preserves (state_inv T C)
    (resolve (shadow_game T C p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: shadow_query_inv.
- case: x; exact: shadow_reveal_inv.
- case: x => j m; exact: shadow_check_inv.
- case: x => t m; exact: shadow_eval_inv.
- exact: shadow_hash_inv.
Qed.

Lemma shadow_adaptive_inv p q b (L : Locations)
    (sep : fseparate L (locations T)) {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMTCR_rom T) c) :
  completed_preserves (state_inv T C) (code_link c (shadow_game T C p q false b)).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h hi.
  have hn := notin_has_separate _ _ _ hl sep.
  rewrite /locations domm_mkfmap !inE /= !negb_or in hn.
  move/andP: hn => [hp hn].
  move/andP: hn => [ht hn].
  move/andP: hn => [hw hn].
  move/andP: hn => [hr hn].
  move/andP: hn => [hm hn].
  move/andP: hn => [hc hn].
  move/andP: hn => [hrow hn].
  move/andP: hn => [hs hn].
  move/andP: hn => [htar hh].
  apply: (state_inv_put T C h l v _ hi).
  move=> l' hl'.
  fmap_invert hl'; by rewrite eq_sym.
- move=> o ho x.
  exact: shadow_oracle_inv.
Qed.

End Preservation.
