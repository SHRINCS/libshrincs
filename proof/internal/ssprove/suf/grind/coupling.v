(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.coupling

    Until a seed hit or a marked collision, both strong bits agree with
    a single implicit-row execution. For SCHECK the selected input
    retrieved by the marker is exactly the one named by the public slot. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_table smtcr_state smtcr_invariant
  smtcr_post smtcr_semantics smtcr_check smtcr_sticky heap_erasure
  grind grind_shadow grind_search grind_query
  grind_semantics smtcr_coupling
  completion completed_invariant completed_coupling.
From Shrincs.internal.ssprove.rom Require Import grind_coupling.
From Shrincs.internal.ssprove.suf.grind Require Import shadow state post sticky.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow
  grind_semantics GRing.Theory.
Import strong_shadow.
#[local] Open Scope package_scope.

Section Coupling.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)) (prp : th_N T -> bool).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, enc t m i)).
Context (hN : LosslessCode (th_dN T)).

Lemma shadow_query_exact cap p h pp t m : state_inv T Mb C anchor enc decode prp h ->
  get_heap h (tcr_pp_loc T) = Some pp -> ~~ bad T h ->
  completed_run (query_body T Mb C anchor enc prp cap p true t m) (overlay T h) =
  dmargin (tw_pair (overlay T))
    (completed_run (query_body T Mb C anchor enc prp cap p false t m) h).
Proof.
move=> hi hp hb.
rewrite /query_body !completed_assert.
case hc: (C t); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite overlay_get // !completed_assert.
case hr: (get_heap h tcr_rev_loc); first by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite overlay_get // !completed_assert.
case hcap: (size (get_heap h (tcr_tws_loc T)) < p)%nat; last by
  rewrite dmarginE dlet_unit_ext.
case ht: (anchor t \notin get_heap h (tcr_tws_loc T)); last by
  rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite -overlay_put //.
rewrite /get_pp.
cbn [bind completed_run].
tcr_heap.
rewrite overlay_get //.
tcr_heap.
rewrite hp.
cbn [bind].
apply: completed_transport_bind.
- apply: (grind_coupling.shadow_search_exact T Mb C enc hN prp _ pp); first by tcr_heap.
  move=> x; tcr_heap.
  apply: (pre_unseen T Mb C anchor enc decode prp h pp x hi hr).
  by move: hb; rewrite /bad hp => /norP [_ hb].
- move=> [[y i]|] s; last by rewrite /= dmarginE dlet_unit_ext.
  cbn [completed_run].
  rewrite overlay_get // -overlay_put // overlay_get //.
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  by do 3 rewrite overlay_put //.
Qed.

Lemma shadow_eval_exact h pp t m : state_inv T Mb C anchor enc decode prp h ->
  get_heap h (tcr_pp_loc T) = Some pp -> ~~ bad T h ->
  completed_run
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then pp' ← get_pp T ;; read_hash T ((pp', t), m)
      else read_row T true (t, m)) (overlay T h) =
  dmargin (tw_pair (overlay T))
    (completed_run
      (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
        if r then pp' ← get_pp T ;; read_hash T ((pp', t), m)
        else read_row T false (t, m)) h).
Proof.
move=> hi hp hb.
rewrite !completed_assert.
case: (~~ C t); last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite overlay_get //.
case hr: (get_heap h tcr_rev_loc).
- rewrite /get_pp.
  cbn [bind completed_run].
  rewrite overlay_get // hp.
  apply: (shadow_read_exact T hN h pp _ hp) _.
  right; exact: phase_row hi hr.
- apply: (shadow_row_exact T hN h pp t m hp).
  apply: (pre_unseen T Mb C anchor enc decode prp h pp (t, m) hi hr).
  by move: hb; rewrite /bad hp => /norP [_ hb].
Qed.

Lemma shadow_hash_couple q h pp x : state_inv T Mb C anchor enc decode prp h ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  ndist (bad_pair (bad T))
    (completed_run (hash_body T (row_input T) decode q x) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (hash_body T (row_input T) decode q x) h)).
Proof.
move=> hi hp.
rewrite !shadow_hash_run !overlay_get //.
case: (get_heap h count_loc < q)%nat; last exact: shadow_point.
rewrite overlay_hash_heap.
set s := hash_heap T h x.
have hs : get_heap s (tcr_pp_loc T) = Some pp by rewrite /s /hash_heap; tcr_heap.
case hr: (get_heap h tcr_rev_loc).
- rewrite (grind_coupling.shadow_paid_exact T (row_input T) decode hN
    s pp x hs) ?shadow_ndist //.
  rewrite /s /hash_heap; tcr_heap.
  exact: phase_row hi hr.
- case hx: (x.1.1 == pp).
  + have hb : bad T s.
    { rewrite /s /hash_heap /bad; tcr_heap.
      by rewrite hp hr in_cons eq_sym hx /= orbT. }
    have hb' : bad T (overlay T s) by rewrite overlay_bad.
    have hn k (hk : bad T k) :
        ndist (bad_pair (bad T)) (completed_run (read_hash T x) k) = dnull.
    { apply: ndist_all_bad => out ho.
      have [_ hm] := protected_read_code T k x k (protected_refl T k) out ho.
      exact: hm hk. }
    by rewrite (hn s hb) (hn _ hb') dmarginE dlet_null_ext.
  + rewrite (shadow_read_exact T hN s pp x hs) ?shadow_ndist //.
    by left; rewrite hx.
Qed.

Lemma overlay_post_inv h pp : state_inv T Mb C anchor enc decode prp h ->
  get_heap h (tcr_pp_loc T) = Some pp -> get_heap h tcr_rev_loc = true ->
  state_inv T Mb C anchor enc decode prp (overlay T h).
Proof.
move=> hi hp hr.
have hrow := phase_row T Mb C anchor enc decode prp h hi hr.
constructor.
- move=> a u v; rewrite !overlay_get //.
  exact: (target_reserved T Mb C anchor enc decode prp h hi).
- move=> a m y; rewrite !overlay_get //.
  exact: (target_selected T Mb C anchor enc decode prp h hi).
- move=> j t m i; rewrite !overlay_get //.
  exact: (record_target T Mb C anchor enc decode prp h hi).
- move=> x y a z; rewrite overlay_row /row_table emptymE; by [].
- move=> j t m i y.
  rewrite (overlay_get T h (stcrp_option.stcr_option_tgts_loc T Mb)) //.
  rewrite (overlay_get T h (targets_loc T (row_input T))) //.
  rewrite (overlay_get T h tcr_rev_loc) // hr.
  move=> ht hy pp' hp'.
  have he : pp' = pp by move: hp'; rewrite overlay_get // hp => -[->].
  subst pp'.
  rewrite (overlay_map T h pp hp) hrow splice_nil.
  have hc := target_coherent T Mb C anchor enc decode prp h hi j t m i y ht hy.
  by rewrite hr in hc; apply: hc.
- by rewrite overlay_get // hr.
- by move=> _; rewrite overlay_row.
- by rewrite !overlay_get // hp.
- rewrite overlay_get // hr overlay_bad => _ hb x y.
  rewrite (overlay_map T h pp hp) hrow splice_nil.
  rewrite !overlay_get //.
  exact: (table_clean T Mb C anchor enc decode prp h hi hr hb x y).
Qed.

Lemma shadow_check_tail_couple h pp j t m0 i0 y0 m ctr b :
  state_inv T Mb C anchor enc decode prp h ->
  get_heap h tcr_rev_loc = true -> get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  getm (get_heap h (targets_loc T (row_input T))) (anchor t) = Some (enc t m0 i0, y0) ->
  C (enc t m ctr).1 -> enc t m ctr != enc t m0 i0 ->
  let x := ((pp, (enc t m ctr).1), (enc t m ctr).2) in
  let x0 := ((pp, (enc t m0 i0).1), (enc t m0 i0).2) in
  ndist (bad_pair (bad T)) (completed_run
    (y ← read_hash T x ;; mark T (row_input T) decode x y ;;
      y0' ← read_hash T x0 ;; ret (if b then y == y0' else false)) (overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) (completed_run
    (y ← read_hash T x ;; mark T (row_input T) decode x y ;;
      y0' ← read_hash T x0 ;; ret false) h)).
Proof.
move=> hi hr hp ht hy hc hm x x0.
have hi' := overlay_post_inv h pp hi hp hr.
have hr' : get_heap (overlay T h) tcr_rev_loc = true by rewrite overlay_get.
have hp' : get_heap (overlay T h) (tcr_pp_loc T) = Some pp by rewrite overlay_get.
have ht' :
    getm (get_heap (overlay T h) (stcrp_option.stcr_option_tgts_loc T Mb)) j
      = Some (t, (m0, i0))
  by rewrite overlay_get.
have hy' :
    getm (get_heap (overlay T h) (targets_loc T (row_input T))) (anchor t)
      = Some (enc t m0 i0, y0)
  by rewrite overlay_get.
rewrite (shadow_check_tail T Mb C anchor enc decode prp hN _
  pp j t m0 i0 y0 x b hi' hr' hp' ht' hy').
rewrite (shadow_check_tail T Mb C anchor enc decode prp hN h
  pp j t m0 i0 y0 x false hi hr hp ht hy).
rewrite (grind_coupling.shadow_paid_exact T (row_input T) decode hN h pp x hp
  (phase_row T Mb C anchor enc decode prp h hi hr)).
rewrite dlet_dmargin_ext !ndist_dlet dmargin_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[y|] s] ho z' /=;
  rewrite /ndist !dlet_unit_ext /bad_pair /tw_pair /= overlay_bad;
  case hb: (bad T s); rewrite dmarginE ?dlet_null_ext ?dlet_unit_ext //.
have hmiss := grind_coupling.shadow_paid_good T (row_input T) decode hN h x y s ho (negbT hb).
have [htclass _] := record_target T Mb C anchor enc decode prp h hi j t m0 i0 ht.
rewrite /collision /x /= hp -(surjective_pairing (enc t m ctr))
  (decode_enc t m ctr htclass hc) hy /= eqxx /= hm /= in hmiss.
by rewrite hmiss; case: b.
Qed.

Lemma shadow_check_couple q h pp b j m ctr : state_inv T Mb C anchor enc decode prp h ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  ndist (bad_pair (bad T))
    (completed_run (check_body T Mb decode C enc q b j m ctr) (overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T))
    (completed_run (check_body T Mb decode C enc q false j m ctr) h)).
Proof.
move=> hi hp.
rewrite /check_body.
cbn [completed_run].
rewrite overlay_get // !completed_assert.
case hr: (get_heap h tcr_rev_loc); last exact: shadow_point.
rewrite /getSome.
cbn [bind completed_run].
rewrite overlay_get // hp !assertD_true.
cbn [bind completed_run].
rewrite overlay_get //.
case ht: (getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j)
  => [[t [m0 i0]]|]; last exact: shadow_point.
case hc: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0));
  last exact: shadow_point.
rewrite /rom_charge.
cbn [bind completed_run].
rewrite overlay_get //.
case: (get_heap h count_loc < q)%nat; last by
  rewrite !assertD_false !completed_bind_fail; apply: shadow_point.
rewrite !assertD_true.
cbn [bind completed_run].
rewrite -overlay_put //.
have hi' := state_inv_count T Mb C anchor enc decode prp h (get_heap h count_loc).+1 hi.
have [_ [_ [y0 hy0]]] := record_target T Mb C anchor enc decode prp h hi j t m0 i0 ht.
move/andP: hc => [/andP [hc0 hc] hm].
apply: (shadow_check_tail_couple _ pp j t m0 i0 y0 m ctr b hi'); by tcr_heap.
Qed.

Lemma shadow_oracle_couple cap p q b pp o x :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  forall h, state_inv T Mb C anchor enc decode prp h -> get_heap h (tcr_pp_loc T) = Some pp ->
  ndist (bad_pair (bad T))
    (completed_run
      (resolve (shadow_game T Mb decode C anchor enc prp cap p q true b) o x) (overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T))
    (completed_run
      (resolve (shadow_game T Mb decode C anchor enc prp cap p q false false) o x) h)).
Proof.
move=> ho h hi hp.
case hb: (bad T h).
- have hn real bit s (hs : bad T s) :
      ndist (bad_pair (bad T))
        (completed_run
          (resolve (shadow_game T Mb decode C anchor enc prp cap p q real bit) o x) s) = dnull.
  { apply: ndist_all_bad => out hout.
    exact: (shadow_oracle_bad T Mb C anchor enc decode prp
      cap p q real bit o x ho s hs out hout). }
  rewrite (hn false false h hb) (hn true b (overlay T h)) ?overlay_bad //.
  by rewrite dmarginE dlet_null_ext.
- have hnb := negbT hb.
  fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
  + case: x => t m.
    rewrite coerce_kleisliE (shadow_query_exact cap p h pp t m hi hp hnb).
    exact: shadow_ndist.
  + case: x.
    rewrite coerce_kleisliE (shadow_reveal_exact T h pp hp).
    exact: shadow_ndist.
  + case: x => j [m ctr].
    rewrite coerce_kleisliE.
    exact: shadow_check_couple hi hp.
  + case: x => t m.
    rewrite coerce_kleisliE (shadow_eval_exact h pp t m hi hp hnb).
    exact: shadow_ndist.
  + exact: shadow_hash_couple hi hp.
Qed.

End Coupling.
