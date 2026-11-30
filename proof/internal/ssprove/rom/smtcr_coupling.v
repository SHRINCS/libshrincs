(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_coupling

    The implicit row agrees with the real lazy table until a paid query
    guesses its seed or finds a collision with a frozen target. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_table smtcr_state smtcr_invariant
  smtcr_post smtcr_semantics smtcr_check smtcr_sticky heap_erasure
  completion completed_invariant completed_coupling.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow GRing.Theory.
#[local] Open Scope package_scope.

Section Coupling.
Context (T : thf) (hN : LosslessCode (th_dN T)).

Lemma shadow_point {A : choiceType} (a : A) h :
  ndist (bad_pair (bad T)) (dunit (a, overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) (dunit (a, h))).
Proof.
rewrite /ndist !dlet_unit_ext /bad_pair /= overlay_bad.
case: (bad T h).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma shadow_ndist {A : choiceType} (mu : {distr (A * heap) / Axioms.R}) :
  ndist (bad_pair (bad T)) (dmargin (tw_pair (overlay T)) mu) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) mu).
Proof.
rewrite /ndist dlet_dmargin_ext dmargin_dlet_ext.
apply: eq_dlet => -[a h].
rewrite /bad_pair /tw_pair /= overlay_bad.
case: (bad T h).
- by rewrite dmarginE dlet_null_ext.
- by rewrite dmarginE dlet_unit_ext.
Qed.

Lemma shadow_row_exact h pp t m : get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (map_loc T)) ((pp, t), m) = None ->
  completed_run (read_row T true (t, m)) (overlay T h) =
  dmargin (tw_pair (overlay T)) (completed_run (read_row T false (t, m)) h).
Proof.
move=> hp hm.
rewrite /read_row /get_pp.
cbn [bind completed_run].
rewrite overlay_get // hp /read_hash /rom_read.
cbn [bind completed_run].
rewrite (overlay_map T h pp hp) splice_get_row.
case: (getm (row_table T (get_heap h (row_loc T))) (t, m)) => [y|].
- by rewrite dmarginE dlet_unit_ext.
- rewrite hm !completed_dist_bind // dmargin_dlet_ext.
  apply: eq_dlet => y /=.
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  by rewrite (overlay_insert_row T h pp (t, m) y hp) (overlay_map T h pp hp).
Qed.

Lemma shadow_read_exact h pp x : get_heap h (tcr_pp_loc T) = Some pp ->
  (x.1.1 != pp \/ get_heap h (row_loc T) = [::]) ->
  completed_run (read_hash T x) (overlay T h) =
  dmargin (tw_pair (overlay T)) (completed_run (read_hash T x) h).
Proof.
move=> hp hs.
have he : getm (get_heap (overlay T h) (map_loc T)) x =
    getm (get_heap h (map_loc T)) x.
{ rewrite (overlay_map T h pp hp).
  case: hs => [hx|hr]; first exact: splice_get_other.
  by rewrite hr splice_nil. }
rewrite /read_hash /rom_read /= he.
case: (getm (get_heap h (map_loc T)) x) => [y|].
- by rewrite dmarginE dlet_unit_ext.
- rewrite !completed_dist_bind // dmargin_dlet_ext.
  apply: eq_dlet => y /=.
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  case: hs => [hx|hr].
  + by rewrite (overlay_insert_other T h pp x y hp hx).
  + by rewrite (overlay_insert_after T h pp x y hp hr).
Qed.

Lemma shadow_mark_exact h x y :
  completed_run (mark T x y) (overlay T h) =
  dmargin (tw_pair (overlay T)) (completed_run (mark T x y) h).
Proof.
rewrite !shadow_mark_run dmarginE dlet_unit_ext /tw_pair /= /mark_heap.
rewrite !overlay_get //.
by rewrite overlay_put.
Qed.

Lemma shadow_paid_exact h pp x : get_heap h (tcr_pp_loc T) = Some pp ->
  get_heap h (row_loc T) = [::] ->
  completed_run (y ← read_hash T x ;; mark T x y ;; ret y) (overlay T h) =
  dmargin (tw_pair (overlay T))
    (completed_run (y ← read_hash T x ;; mark T x y ;; ret y) h).
Proof.
move=> hp hr.
apply: completed_transport_bind.
- exact: shadow_read_exact hp (or_intror hr).
- move=> y s.
  apply: completed_transport_bind; first exact: shadow_mark_exact.
  move=> u s'.
  by rewrite /= dmarginE dlet_unit_ext.
Qed.

Lemma shadow_reveal_exact h pp : get_heap h (tcr_pp_loc T) = Some pp ->
  completed_run
    (pp' ← get_pp T ;; flush T true pp' ;; #put tcr_rev_loc := true ;; ret pp')
    (overlay T h) =
  dmargin (tw_pair (overlay T))
    (completed_run
      (pp' ← get_pp T ;; flush T false pp' ;; #put tcr_rev_loc := true ;; ret pp') h).
Proof.
move=> hp.
rewrite /get_pp.
cbn [bind completed_run].
rewrite overlay_get // hp.
rewrite dmarginE dlet_unit_ext /tw_pair /=.
by rewrite overlay_put // (overlay_flush T h pp hp).
Qed.

Lemma shadow_query_exact C p h pp t m : state_inv T C h ->
  get_heap h (tcr_pp_loc T) = Some pp -> ~~ bad T h ->
  completed_run (query_body T C p true t m) (overlay T h) =
  dmargin (tw_pair (overlay T)) (completed_run (query_body T C p false t m) h).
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
case ht: (t \notin get_heap h (tcr_tws_loc T)); last by
  rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
rewrite overlay_get //.
rewrite -overlay_put //.
rewrite -overlay_put //.
apply: completed_transport_bind.
- apply: (shadow_row_exact _ pp); first by tcr_heap.
  tcr_heap.
  apply: (pre_unseen T C h pp t m hi hr).
  by move: hb; rewrite /bad hp => /norP [_ hb].
- move=> y s.
  cbn [completed_run].
  rewrite overlay_get // dmarginE dlet_unit_ext /tw_pair /=.
  by rewrite overlay_put.
Qed.

Lemma shadow_eval_exact C h pp t m : state_inv T C h ->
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
  apply: shadow_read_exact hp _.
  right; exact: phase_row hi hr.
- apply: (shadow_row_exact h pp t m hp).
  apply: (pre_unseen T C h pp t m hi hr).
  by move: hb; rewrite /bad hp => /norP [_ hb].
Qed.

Lemma overlay_hash_heap h x :
  hash_heap T (overlay T h) x = overlay T (hash_heap T h x).
Proof.
rewrite /hash_heap !overlay_get //.
by rewrite !overlay_put.
Qed.

Lemma shadow_hash_couple C q h pp x : state_inv T C h ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  ndist (bad_pair (bad T)) (completed_run (hash_body T q x) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (hash_body T q x) h)).
Proof.
move=> hi hp.
rewrite !shadow_hash_run !overlay_get //.
case: (get_heap h count_loc < q)%nat; last exact: shadow_point.
rewrite overlay_hash_heap.
set s := hash_heap T h x.
have hs : get_heap s (tcr_pp_loc T) = Some pp by rewrite /s /hash_heap; tcr_heap.
case hr: (get_heap h tcr_rev_loc).
- rewrite (shadow_paid_exact s pp x hs) ?shadow_ndist //.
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
  + rewrite (shadow_read_exact s pp x hs) ?shadow_ndist //.
    by left; rewrite hx.
Qed.

Lemma overlay_row h : get_heap (overlay T h) (row_loc T) = [::].
Proof. by rewrite /overlay /get_heap remmE eqxx. Qed.

Lemma overlay_post_inv C h pp : state_inv T C h ->
  get_heap h (tcr_pp_loc T) = Some pp -> get_heap h tcr_rev_loc = true ->
  state_inv T C (overlay T h).
Proof.
move=> hi hp hr.
have hrow := phase_row T C h hi hr.
constructor.
- move=> t m y; rewrite overlay_get //.
  move=> ht; have [hc hw] := target_reserved T C h hi t m y ht.
  by split; rewrite ?overlay_get.
- move=> j t m; rewrite overlay_get //.
  move=> ht; have [y hy] := record_target T C h hi j t m ht.
  exists y; by rewrite overlay_get.
- move=> t m y; rewrite overlay_row /row_table emptymE; by [].
- move=> t m y; rewrite overlay_get // => ht.
  rewrite overlay_get // hr => pp' hp'.
  have he : pp' = pp by move: hp'; rewrite overlay_get // hp => -[->].
  subst pp'.
  rewrite (overlay_map T h pp hp) hrow splice_nil.
  have hc := target_coherent T C h hi t m y ht.
  by rewrite hr in hc; apply: hc.
- by rewrite overlay_get // hr.
- by move=> _; rewrite overlay_row.
- by rewrite !overlay_get // hp.
- rewrite overlay_get // hr overlay_bad => _ hb x y.
  rewrite (overlay_map T h pp hp) hrow splice_nil.
  rewrite !overlay_get //.
  exact: (table_clean T C h hi hr hb x y).
Qed.

Lemma shadow_paid_good h x y s :
  (Some y, s) \in dinsupp
    (completed_run (y' ← read_hash T x ;; mark T x y' ;; ret y') h) ->
  ~~ bad T s ->
  collision T (get_heap h (tcr_pp_loc T)) (get_heap h (targets_loc T)) x y = false.
Proof.
rewrite (shadow_paid_read_run T hN).
case he: (getm (get_heap h (map_loc T)) x) => [y'|].
- move=> /in_dunit [<- ->].
  rewrite /bad /mark_heap; tcr_heap.
  by move=> /norP [/norP [_ /negbTE hc] _].
- move=> /dinsupp_dlet [y' hy ho].
  move: ho; rewrite -in_dinsupp => /in_dunit [<- ->].
  rewrite /bad /mark_heap; tcr_heap.
  by move=> /norP [/norP [_ /negbTE hc] _].
Qed.

Lemma shadow_check_tail_couple C h pp t m0 y0 m b : state_inv T C h ->
  get_heap h tcr_rev_loc = true -> get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (targets_loc T)) t = Some (m0, y0) ->
  ndist (bad_pair (bad T)) (completed_run
    (y ← read_hash T ((pp, t), m) ;; mark T ((pp, t), m) y ;;
      y0' ← read_hash T ((pp, t), m0) ;;
      ret (if b then (m != m0) && (y == y0') else false)) (overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T)) (completed_run
    (y ← read_hash T ((pp, t), m) ;; mark T ((pp, t), m) y ;;
      y0' ← read_hash T ((pp, t), m0) ;; ret false) h)).
Proof.
move=> hi hr hp ht.
have hi' := overlay_post_inv C h pp hi hp hr.
have hr' : get_heap (overlay T h) tcr_rev_loc = true by rewrite overlay_get.
have hp' : get_heap (overlay T h) (tcr_pp_loc T) = Some pp by rewrite overlay_get.
have ht' : getm (get_heap (overlay T h) (targets_loc T)) t = Some (m0, y0)
  by rewrite overlay_get.
rewrite (shadow_check_tail T C hN _ pp t m0 y0 m b hi' hr' hp' ht').
rewrite (shadow_check_tail T C hN h pp t m0 y0 m false hi hr hp ht).
rewrite (shadow_paid_exact h pp ((pp, t), m) hp (phase_row T C h hi hr)).
rewrite dlet_dmargin_ext !ndist_dlet dmargin_dlet_ext.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[y|] s] ho z' /=;
  rewrite /ndist !dlet_unit_ext /bad_pair /tw_pair /= overlay_bad;
  case hb: (bad T s); rewrite dmarginE ?dlet_null_ext ?dlet_unit_ext //.
have hc := shadow_paid_good h ((pp, t), m) y s ho (negbT hb).
rewrite /collision hp ht /= eqxx /= in hc.
by rewrite hc; case: b.
Qed.

Lemma shadow_check_couple C q h pp b j m : state_inv T C h ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  ndist (bad_pair (bad T)) (completed_run (check_body T q b j m) (overlay T h)) =
  dmargin (tw_pair (overlay T))
    (ndist (bad_pair (bad T)) (completed_run (check_body T q false j m) h)).
Proof.
move=> hi hp.
rewrite /check_body.
cbn [completed_run].
rewrite overlay_get // !completed_assert.
case hr: (get_heap h tcr_rev_loc); last exact: shadow_point.
cbn [completed_run].
rewrite overlay_get //.
case ht: (getm (get_heap h (tcr_tgts_loc T)) j) => [[t m0]|]; last exact: shadow_point.
rewrite /rom_charge.
cbn [bind completed_run].
rewrite overlay_get //.
case: (get_heap h count_loc < q)%nat; last by
  rewrite assertD_false !completed_bind_fail; apply: shadow_point.
rewrite assertD_true.
cbn [bind completed_run].
rewrite /get_pp.
cbn [bind completed_run].
tcr_heap.
rewrite overlay_get // hp.
rewrite -overlay_put //.
have hi' := state_inv_count T C h (get_heap h count_loc).+1 hi.
have [y0 hy0] := record_target T C h hi j t m0 ht.
apply: (shadow_check_tail_couple C _ pp t m0 y0 m b hi'); by tcr_heap.
Qed.

Lemma shadow_oracle_couple C p q b pp o x : fhas (I_SMTCR_rom T) o ->
  forall h, state_inv T C h -> get_heap h (tcr_pp_loc T) = Some pp ->
  ndist (bad_pair (bad T))
    (completed_run (resolve (shadow_game T C p q true b) o x) (overlay T h)) =
  dmargin (tw_pair (overlay T)) (ndist (bad_pair (bad T))
    (completed_run (resolve (shadow_game T C p q false false) o x) h)).
Proof.
move=> ho h hi hp.
case hb: (bad T h).
- have hn real bit s (hs : bad T s) :
      ndist (bad_pair (bad T))
        (completed_run (resolve (shadow_game T C p q real bit) o x) s) = dnull.
  { apply: ndist_all_bad => out hout.
    exact: (shadow_oracle_bad T C p q real bit o x ho s hs out hout). }
  rewrite (hn false false h hb) (hn true b (overlay T h)) ?overlay_bad //.
  by rewrite dmarginE dlet_null_ext.
- have hnb := negbT hb.
  fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
  + case: x => t m.
    rewrite coerce_kleisliE (shadow_query_exact C p h pp t m hi hp hnb).
    exact: shadow_ndist.
  + case: x.
    rewrite coerce_kleisliE (shadow_reveal_exact h pp hp).
    exact: shadow_ndist.
  + case: x => j m.
    rewrite coerce_kleisliE.
    exact: shadow_check_couple hi hp.
  + case: x => t m.
    rewrite coerce_kleisliE (shadow_eval_exact C h pp t m hi hp hnb).
    exact: shadow_ndist.
  + exact: shadow_hash_couple hi hp.
Qed.

End Coupling.
