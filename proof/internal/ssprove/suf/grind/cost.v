(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.cost

    Each fresh paid candidate has at most one matching output, even
    when its digest matches the target digest. A cached candidate is
    harmless on a good run. The seed guesses and candidate trials share
    the existing SM-TCR potential. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_exchange.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_post
  smtcr_sticky smtcr_semantics smtcr_check smtcr_phase smtcr_preservation
  smtcr_numeric smtcr_cost smtcr_seed_cost
  grind grind_shadow grind_semantics
  grind_post grind_cost
  completion completed_invariant completed_potential smud_invariant.
From Shrincs.internal.ssprove.rom Require Import grind_oracle_cost.
From Shrincs.internal.ssprove.suf.grind Require Import
  shadow state post sticky preservation.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow
  grind_semantics grind_post grind_cost
  GRing.Theory Num.Theory Order.POrderTheory.
Import strong_shadow.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section OracleCost.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T))
  (prp : th_N T -> bool) (q N : nat).
Context (lossN : LosslessCode (th_dN T)).

Lemma cost_query cap p h t m :
  contracts (cost T q N) (query_body T Mb C anchor enc prp cap p false t m) h.
Proof.
apply: contracts_constant (cost_nonnegative T q N h) _ => out ho.
have hp : completed_preserves (fun s => cost T q N s = cost T q N h)
    (query_body T Mb C anchor enc prp cap p false t m).
{ apply: sticky.query_preserves; first exact: completed_ret_preserves.
  - move=> x s hs z; rewrite /read_row /=.
    case: (getm (row_table T (get_heap s (row_loc T))) x) => [y|];
      first by move=> /in_dunit ->.
    move=> /completed_dist_support [->|[y hz]]; first exact: hs.
    move: hz => /in_dunit -> /=.
    by rewrite cost_put.
  - by move=> s v hs; rewrite cost_put.
  - by move=> s v hs; rewrite cost_put.
  - by move=> s v hs; rewrite cost_put. }
by rewrite (hp h erefl out ho).
Qed.

Lemma cost_eval h t m : state_inv T Mb C anchor enc decode prp h ->
  contracts (cost T q N)
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then pp ← get_pp T ;; read_hash T ((pp, t), m)
      else read_row T false (t, m)) h.
Proof.
move=> hi F hf; rewrite completed_assert.
case: (~~ C t); last by rewrite dlet_unit_ext; apply: hf.
cbn [completed_run].
case hr: (get_heap h tcr_rev_loc); last exact: (cost_row T q N (t, m) h F hf).
have hs := phase_seed T Mb C anchor enc decode prp h hi hr.
case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
rewrite /get_pp.
cbn [bind completed_run].
rewrite he.
exact: (cost_read T q N ((pp, t), m) h F hf).
Qed.

Context (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).

Lemma cost_paid h x (F : option (th_N T) * heap -> {distr bool / Axioms.R}) :
  state_inv T Mb C anchor enc decode prp h -> get_heap h tcr_rev_loc = true -> ~~ bad T h ->
  (forall out, F out true <= cost T q N out.2) ->
  (\dlet_(out <- completed_run
    (y ← read_hash T x ;; mark T (row_input T) decode x y ;; ret y) h) F out) true <=
  1 / N%:R + (q - get_heap h count_loc)%:R / N%:R.
Proof.
move=> hi hr hb hf.
rewrite (shadow_paid_read_run T (row_input T) decode lossN).
case he: (getm (get_heap h (map_loc T)) x) => [y|].
- rewrite dlet_unit_ext.
  apply: le_trans (hf (Some y, mark_heap T (row_input T) decode h x y)) _.
  have hc := table_clean T Mb C anchor enc decode prp h hi hr hb x y he.
  rewrite /= /cost /mark_heap /bad; tcr_heap.
  rewrite hc orbF -/(bad T h) (negbTE hb) hr.
  by rewrite lerDr divr_ge0 ?ler0n.
- rewrite dlet_dlet_ext.
  under eq_dlet do rewrite dlet_unit_ext.
  set S := grind_cost.collision_set T (row_input T) decode h x.
  apply: le_trans (finite_sample_point_le N hN (th_N T) (th_dN T) encN injN unifN
    S ((q - get_heap h count_loc)%:R / N%:R) _ true _ _) _.
  + by rewrite divr_ge0 ?ler0n.
  + move=> y hy.
    apply: le_trans (hf _) _.
    have hc := grind_cost.collision_set_miss T (row_input T) decode h x y hy.
    rewrite /= /cost /mark_heap /bad; tcr_heap.
    by rewrite hc orbF -/(bad T h) (negbTE hb) hr.
  + rewrite lerD2r.
    apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
    rewrite -[1%R]/(1%:R) ler_nat /S.
    exact: grind_cost.collision_set_size.
Qed.

Lemma cost_hash h x : state_inv T Mb C anchor enc decode prp h ->
  contracts (cost T q N) (hash_body T (row_input T) decode q x) h.
Proof.
move=> hi F hf; rewrite shadow_hash_run.
case hq: (get_heap h count_loc < q)%nat; last by rewrite dlet_unit_ext; apply: hf.
set s := hash_heap T h x.
case hr: (get_heap h tcr_rev_loc).
- case hb: (bad T h).
  + rewrite /cost hr hb.
    exact: le1_mu1.
  + have hi' := preservation.hash_heap_inv T Mb C anchor enc decode prp h x hi.
    have hr' : get_heap s tcr_rev_loc = true by rewrite /s /hash_heap; tcr_heap.
    have hb' : ~~ bad T s.
    { rewrite /s /hash_heap /bad; tcr_heap.
      by rewrite hr -/(bad T h) hb. }
    apply: le_trans (cost_paid s x F hi' hr' hb' hf) _.
    rewrite /s /hash_heap; tcr_heap.
    by rewrite (grind_oracle_cost.budget_step q N _ hq) /cost hr hb.
- apply: le_trans (cost_read T q N x s F hf) _.
  by rewrite /s /cost /hash_heap; tcr_heap; rewrite hr.
Qed.

Lemma cost_check h b j m ctr : state_inv T Mb C anchor enc decode prp h ->
  contracts (cost T q N) (check_body T Mb decode C enc q b j m ctr) h.
Proof.
move=> hi F hf.
rewrite /check_body.
cbn [completed_run].
rewrite completed_assert.
case hr: (get_heap h tcr_rev_loc); last by rewrite dlet_unit_ext; apply: hf.
case hb: (bad T h); first by rewrite /cost hr hb; apply: le1_mu1.
have hseed := phase_seed T Mb C anchor enc decode prp h hi hr.
case hp: (get_heap h (tcr_pp_loc T)) => [pp|] in hseed; last by [].
rewrite /getSome.
cbn [bind completed_run].
rewrite hp assertD_true.
cbn [bind completed_run].
case ht: (getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j)
  => [[t [m0 i0]]|]; last by rewrite dlet_unit_ext; apply: hf.
case hc: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0));
  last by rewrite dlet_unit_ext; apply: hf.
rewrite /rom_charge.
cbn [bind completed_run].
case hq: (get_heap h count_loc < q)%nat; last by
  rewrite assertD_false completed_bind_fail dlet_unit_ext; apply: hf.
rewrite assertD_true.
cbn [bind completed_run].
have hi' := state_inv_count T Mb C anchor enc decode prp h (get_heap h count_loc).+1 hi.
have [_ [_ [y0 hy0]]] := record_target T Mb C anchor enc decode prp h hi j t m0 i0 ht.
set s := set_heap h count_loc (get_heap h count_loc).+1.
have hr' : get_heap s tcr_rev_loc = true by rewrite /s get_set_heap_neq.
have hp' : get_heap s (tcr_pp_loc T) = Some pp by rewrite /s get_set_heap_neq.
have ht' : getm (get_heap s (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0))
  by rewrite /s get_set_heap_neq.
have hy' : getm (get_heap s (targets_loc T (row_input T))) (anchor t) = Some (enc t m0 i0, y0)
  by rewrite /s get_set_heap_neq.
rewrite (post.shadow_check_tail T Mb C anchor enc decode prp lossN s pp j t m0 i0 y0
  ((pp, (enc t m ctr).1), (enc t m ctr).2) b hi' hr' hp' ht' hy').
rewrite dlet_dlet_ext.
under eq_dlet do rewrite dlet_unit_ext.
have hb' : ~~ bad T s by rewrite /s bad_put // hb.
apply: le_trans (cost_paid
  s ((pp, (enc t m ctr).1), (enc t m ctr).2) _ hi' hr' hb' _) _.
- move=> out; exact: hf.
- rewrite /s get_set_heap_eq (grind_oracle_cost.budget_step q N _ hq) /cost hr hb.
  exact: lexx.
Qed.

Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).
Context (lossPP : LosslessCode (th_dPP T)).

Lemma cost_reveal h :
  state_inv T Mb C anchor enc decode prp h ->
  phase_inv T h -> numeric T q h ->
  contracts (cost T q N)
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp) h.
Proof.
move=> hi hp hn F hf.
rewrite (shadow_reveal_run T lossPP).
case hr: (get_heap h tcr_rev_loc).
- have hs := phase_seed T Mb C anchor enc decode prp h hi hr.
  case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
  rewrite he dlet_unit_ext.
  apply: le_trans (hf _) _.
  by rewrite /= /cost /reveal_heap /bad; tcr_heap; rewrite hr.
- have [hseed hhit] := hp hr.
  rewrite hseed dlet_dlet_ext.
  under eq_dlet do rewrite dlet_unit_ext.
  rewrite /cost hr.
  apply: le_trans (finite_sample_point_le N hN (th_PP T) (th_dPP T)
    encPP injPP unifPP (fset (get_heap h (seeds_loc T)))
    ((q - get_heap h count_loc)%:R / N%:R) _ true _ _) _.
  + by rewrite divr_ge0 ?ler0n.
  + move=> pp hpp.
    apply: le_trans (hf _) _.
    rewrite /= (reveal_seed_cost T q N) hhit /=.
    by move: hpp; rewrite in_fset => /negbTE ->.
  + rewrite -mulrDl -natrD.
    apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
    rewrite ler_nat; exact: (seed_set_budget T q h hn).
Qed.

Lemma cost_oracle cap p b o x h : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  state_inv T Mb C anchor enc decode prp h -> phase_inv T h -> numeric T q h ->
  contracts (cost T q N)
    (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x) h.
Proof.
move=> ho hi hp hn; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: cost_query.
- case: x; exact: (cost_reveal h hi hp hn).
- case: x => j [m ctr]; exact: cost_check.
- case: x => t m; exact: cost_eval.
- exact: cost_hash.
Qed.

End OracleCost.
