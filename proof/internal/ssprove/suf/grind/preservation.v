(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.preservation

    The target and table invariants hold on all completed runs. In
    particular a charged SCHECK first records the candidate and then
    reads a target that is already in the table. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow
  grind_semantics smtcr_shadow smtcr_state
  smtcr_invariant smtcr_semantics completion completed_invariant.
From Shrincs.internal.ssprove.suf.grind Require Import shadow state query post.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow
  grind_semantics.
Import strong_shadow.
#[local] Open Scope package_scope.

Section Preservation.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)) (prp : th_N T -> bool).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, enc t m i)).
Context (decode_outside : forall x, ~~ C x.1 -> decode x = None).
Context (hN : LosslessCode (th_dN T)) (hPP : LosslessCode (th_dPP T)).

Lemma shadow_read_inv h x out : state_inv T Mb C anchor enc decode prp h ->
  (if get_heap h tcr_rev_loc then
    forall y, collision T (row_input T) decode (get_heap h (tcr_pp_loc T))
      (get_heap h (targets_loc T (row_input T))) x y = false
   else x.1.1 \in get_heap h (seeds_loc T)) ->
  out \in dinsupp (completed_run (read_hash T x) h) ->
  state_inv T Mb C anchor enc decode prp out.2.
Proof.
move=> hi hs.
rewrite /read_hash /rom_read /=.
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y ho]]; first exact: hi.
  move: ho => /in_dunit -> /=.
  case hr: (get_heap h tcr_rev_loc) in hs.
  + apply: (state_inv_post_table T Mb C anchor enc decode prp h x y hi hr he).
    by move=> _; exact: hs.
  + exact: (state_inv_pre_table T Mb C anchor enc decode prp h x y hi hr hs).
Qed.

Lemma shadow_reveal_inv : completed_preserves (state_inv T Mb C anchor enc decode prp)
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp).
Proof.
move=> h hi out.
rewrite (shadow_reveal_run T hPP).
case hp: (get_heap h (tcr_pp_loc T)) => [pp|].
- move=> /in_dunit -> /=.
  exact: state_inv_reveal hi hp.
- have hr : get_heap h tcr_rev_loc = false.
  { case hr: (get_heap h tcr_rev_loc) => //.
    by move: (phase_seed T Mb C anchor enc decode prp h hi hr); rewrite hp. }
  move=> /dinsupp_dlet [pp hpp ho].
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  apply: state_inv_reveal.
  + exact: state_inv_pre_seed hi hr.
  + exact: get_set_heap_eq.
Qed.

Lemma shadow_eval_inv t m : completed_preserves (state_inv T Mb C anchor enc decode prp)
    (#assert ~~ C t ;;
      revealed ← get tcr_rev_loc ;;
      if revealed then pp ← get_pp T ;; read_hash T ((pp, t), m)
      else read_row T false (t, m)).
Proof.
move=> h hi out.
rewrite completed_assert.
case hc: (C t) => /=; first by move=> /in_dunit ->.
case hr: (get_heap h tcr_rev_loc).
- have hs := phase_seed T Mb C anchor enc decode prp h hi hr.
  case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
  rewrite /get_pp.
  cbn [bind completed_run].
  rewrite he.
  apply: (shadow_read_inv h ((pp, t), m) out hi).
  rewrite hr.
  move=> y; rewrite /collision /= (decode_outside (t, m) (negbT hc)).
  by case: (get_heap h (tcr_pp_loc T)).
- apply: (shadow_row_inv T Mb C anchor enc decode prp h (t, m) out hi hr).
  by move=> a z; rewrite (decode_outside (t, m) (negbT hc)).
Qed.

Lemma state_inv_seeds_same h : state_inv T Mb C anchor enc decode prp h ->
  state_inv T Mb C anchor enc decode prp
    (set_heap h (seeds_loc T) (get_heap h (seeds_loc T))).
Proof.
move=> [hres hsel hrec hrow hco hpre hphase hseed hclean].
constructor; rewrite /bad; tcr_heap; eauto.
Qed.

Lemma hash_heap_inv h x : state_inv T Mb C anchor enc decode prp h ->
  state_inv T Mb C anchor enc decode prp (hash_heap T h x).
Proof.
move=> hi.
have hi' := state_inv_count T Mb C anchor enc decode prp h (get_heap h count_loc).+1 hi.
rewrite /hash_heap.
case hr: (get_heap h tcr_rev_loc).
- have he : get_heap (set_heap h count_loc (get_heap h count_loc).+1)
      (seeds_loc T) = get_heap h (seeds_loc T) by rewrite get_set_heap_neq.
  rewrite -he.
  exact: (state_inv_seeds_same _ hi').
- apply: (state_inv_pre_seeds T Mb C anchor enc decode prp _ _ hi').
  + by rewrite get_set_heap_neq.
  + move=> pp; rewrite get_set_heap_neq //.
    by move=> hs; rewrite in_cons hs orbT.
Qed.

Lemma shadow_hash_inv q x : completed_preserves (state_inv T Mb C anchor enc decode prp)
    (hash_body T (row_input T) decode q x).
Proof.
move=> h hi out.
rewrite shadow_hash_run.
case: (get_heap h count_loc < q)%nat; last by move=> /in_dunit ->.
have hi' := hash_heap_inv h x hi.
case hr: (get_heap h tcr_rev_loc).
- apply: (post.shadow_paid_read_inv T Mb C anchor enc decode prp hN _ x out hi').
  by rewrite /hash_heap !get_set_heap_neq.
- apply: (shadow_read_inv _ x out hi').
  rewrite /hash_heap get_set_heap_neq // get_set_heap_neq // hr get_set_heap_eq.
  by rewrite in_cons eqxx.
Qed.

Lemma shadow_check_inv q b j m ctr :
  completed_preserves (state_inv T Mb C anchor enc decode prp)
    (check_body T Mb decode C enc q b j m ctr).
Proof.
move=> h hi out.
rewrite /check_body.
cbn [completed_run].
rewrite completed_assert.
case hr: (get_heap h tcr_rev_loc); last by move=> /in_dunit ->.
have hseed := phase_seed T Mb C anchor enc decode prp h hi hr.
case hp: (get_heap h (tcr_pp_loc T)) => [pp|] in hseed; last by [].
rewrite /getSome.
cbn [bind completed_run].
rewrite hp probability.assertD_true.
cbn [bind completed_run].
case ht: (getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j)
  => [[t [m0 i0]]|]; last by move=> /in_dunit ->.
case hc: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0));
  last by move=> /in_dunit ->.
rewrite /rom_charge.
cbn [bind completed_run].
case hq: (get_heap h count_loc < q)%nat; last first.
{ rewrite probability.assertD_false completed_bind_fail => /in_dunit ->.
  exact: hi. }
rewrite probability.assertD_true.
cbn [bind completed_run].
set s := set_heap h count_loc (get_heap h count_loc).+1.
have hi' := state_inv_count T Mb C anchor enc decode prp h (get_heap h count_loc).+1 hi.
have hr' : get_heap s tcr_rev_loc = true by rewrite /s get_set_heap_neq.
have hp' : get_heap s (tcr_pp_loc T) = Some pp by rewrite /s get_set_heap_neq.
have ht' : getm (get_heap s (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0))
  by rewrite /s get_set_heap_neq.
have [_ [_ [y0 hy0]]] := record_target T Mb C anchor enc decode prp s hi' j t m0 i0 ht'.
rewrite (shadow_check_tail T Mb C anchor enc decode prp hN s pp j t m0 i0 y0
  ((pp, (enc t m ctr).1), (enc t m ctr).2) b hi' hr' hp' ht' hy0).
move=> /dinsupp_dlet [o ho hout].
move: hout; rewrite -in_dinsupp => /in_dunit -> /=.
exact: (post.shadow_paid_read_inv T Mb C anchor enc decode prp hN s _ o hi' hr' ho).
Qed.

Lemma shadow_oracle_inv cap p q b o x :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (state_inv T Mb C anchor enc decode prp)
    (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m.
  exact: (shadow_query_inv T Mb C anchor enc decode prp decode_enc hN cap p t m).
- case: x; exact: shadow_reveal_inv.
- case: x => j [m ctr]; exact: shadow_check_inv.
- case: x => t m; exact: shadow_eval_inv.
- exact: shadow_hash_inv.
Qed.

End Preservation.
