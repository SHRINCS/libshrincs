(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_oracle_cost

    Each paid candidate consumes one unit of the same probability budget. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_post
  smtcr_sticky smtcr_semantics smtcr_check smtcr_phase smtcr_preservation
  smtcr_numeric smtcr_cost smtcr_seed_cost
  completion completed_invariant completed_potential smud_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section OracleCost.
Context (T : thf) (C : th_T T -> bool) (q N : nat).
Context (lossN : LosslessCode (th_dN T)).

Lemma budget_step n : (n < q)%nat ->
  1 / N%:R + (q - n.+1)%:R / N%:R = (q - n)%:R / N%:R :> Axioms.R.
Proof.
move=> hq.
rewrite -mulrDl -[1%R]/(1%:R) -natrD add1n subnSK //.
Qed.

Lemma cost_query p h t m : state_inv T C h ->
  contracts (cost T q N) (query_body T C p false t m) h.
Proof.
move=> hi F hf.
case hc: (C t); last by
  rewrite /query_body completed_assert hc dlet_unit_ext; apply: hf.
case hr: (get_heap h tcr_rev_loc); first by
  rewrite /query_body completed_assert hc /= hr completed_assert /= dlet_unit_ext; apply: hf.
case hp: (size (get_heap h (tcr_tws_loc T)) < p)%nat; last by
  rewrite /query_body completed_assert hc /= hr completed_assert /=
    completed_assert hp dlet_unit_ext; apply: hf.
case ht: (t \notin get_heap h (tcr_tws_loc T)); last by
  rewrite /query_body completed_assert hc /= hr completed_assert /=
    completed_assert hp completed_assert ht dlet_unit_ext; apply: hf.
rewrite (shadow_query_run T C lossN p h t m hi hc hr hp ht) dlet_dlet_ext.
apply: dlet_support_le (cost_nonnegative T q N h) _ => y hy.
rewrite dlet_unit_ext.
apply: le_trans (hf _) _.
by rewrite /= /cost /query_heap; tcr_heap; rewrite hr.
Qed.

Lemma cost_eval h t m : state_inv T C h ->
  contracts (cost T q N)
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then pp ← get_pp T ;; read_hash T ((pp, t), m)
      else read_row T false (t, m)) h.
Proof.
move=> hi F hf; rewrite completed_assert.
case: (~~ C t); last by rewrite dlet_unit_ext; apply: hf.
cbn [completed_run].
case hr: (get_heap h tcr_rev_loc); last exact: (cost_row T q N (t, m) h F hf).
have hs := phase_seed T C h hi hr.
case he: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
rewrite /get_pp.
cbn [bind completed_run].
rewrite he.
exact: (cost_read T q N ((pp, t), m) h F hf).
Qed.

Context (hN : (0 < N)%nat).
Context (encN : 'I_N -> th_N T) (injN : injective encN).
Context (unifN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).

Lemma cost_hash h x : state_inv T C h ->
  contracts (cost T q N) (hash_body T q x) h.
Proof.
move=> hi F hf; rewrite shadow_hash_run.
case hq: (get_heap h count_loc < q)%nat; last by rewrite dlet_unit_ext; apply: hf.
set s := hash_heap T h x.
case hr: (get_heap h tcr_rev_loc).
- case hb: (bad T h).
  + rewrite /cost hr hb.
    exact: le1_mu1.
  + have hi' := hash_heap_inv T C h x hi.
    have hr' : get_heap s tcr_rev_loc = true by rewrite /s /hash_heap; tcr_heap.
    have hb' : ~~ bad T s.
    { rewrite /s /hash_heap /bad; tcr_heap.
      by rewrite hr -/(bad T h) hb. }
    apply: le_trans (cost_paid T q N hN encN injN unifN lossN C s x F hi' hr' hb' hf) _.
    rewrite /s /hash_heap; tcr_heap.
    by rewrite (budget_step _ hq) /cost hr hb.
- apply: le_trans (cost_read T q N x s F hf) _.
  by rewrite /s /cost /hash_heap; tcr_heap; rewrite hr.
Qed.

Lemma cost_check h b j m : state_inv T C h ->
  contracts (cost T q N) (check_body T q b j m) h.
Proof.
move=> hi F hf.
rewrite /check_body.
cbn [completed_run].
rewrite completed_assert.
case hr: (get_heap h tcr_rev_loc); last by rewrite dlet_unit_ext; apply: hf.
case hb: (bad T h); first by rewrite /cost hr hb; apply: le1_mu1.
cbn [completed_run].
case ht: (getm (get_heap h (tcr_tgts_loc T)) j) => [[t m0]|]; last by
  rewrite dlet_unit_ext; apply: hf.
rewrite /rom_charge.
cbn [bind completed_run].
case hq: (get_heap h count_loc < q)%nat; last by
  rewrite assertD_false completed_bind_fail dlet_unit_ext; apply: hf.
rewrite assertD_true.
cbn [bind completed_run].
have hi' := state_inv_count T C h (get_heap h count_loc).+1 hi.
have [y0 hy0] := record_target T C h hi j t m0 ht.
have hs := phase_seed T C h hi hr.
case hp: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
rewrite /get_pp.
cbn [bind completed_run].
tcr_heap.
rewrite hp.
rewrite (shadow_check_tail T C lossN _ pp t m0 y0 m b hi'); try by tcr_heap.
rewrite dlet_dlet_ext.
under eq_dlet do rewrite dlet_unit_ext.
set s := set_heap h count_loc (get_heap h count_loc).+1.
have hr' : get_heap s tcr_rev_loc = true by rewrite /s get_set_heap_neq.
have hb' : ~~ bad T s by rewrite /s bad_put // hb.
apply: le_trans (cost_paid T q N hN encN injN unifN lossN C s ((pp, t), m)
  _ hi' hr' hb' _) _.
- move=> out; exact: hf.
- rewrite /s get_set_heap_eq (budget_step _ hq) /cost hr hb.
  exact: lexx.
Qed.

Context (encPP : 'I_N -> th_PP T) (injPP : injective encPP).
Context (unifPP : Pr_fst (th_dPP T) = dmargin encPP (uniform N).π2).
Context (lossPP : LosslessCode (th_dPP T)).

Lemma cost_oracle p b o x h : fhas (I_SMTCR_rom T) o ->
  state_inv T C h -> phase_inv T h -> numeric T q h ->
  contracts (cost T q N) (resolve (shadow_game T C p q false b) o x) h.
Proof.
move=> ho hi hp hn; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: cost_query.
- case: x; exact: (cost_reveal T q N hN encPP injPP unifPP lossPP C h hi hp hn).
- case: x => j m; exact: cost_check.
- case: x => t m; exact: cost_eval.
- exact: cost_hash.
Qed.

End OracleCost.
