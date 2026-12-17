(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.opening

    The outer forger is already renamed away from the simulation. Keep
    these names through the OpenPRE reduction so the history proof refers
    to the same locations. The public games and their parameters are the
    ones used for ordinary forgeries. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre games.open_pre_average
  games.open_pre_events games.open_pre_defer games.open_pre_run
  games.open_pre_bound games.open_pre_bridge games.tcr_run games.dspr.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes fors.sim_sign_rel fors.parse
  fors.itsr fors.sim_link model.fors model.hypertree model.signature
  hypertree.forgery bridge.digest bridge.digits bridge.verify instance
  fors.cover_hop fors.sim_final fors.sim_bound fors.forger_form.
From Shrincs.internal.ssprove.suf.sl Require Import ladder cases cover_bound.
From extructures Require Import fperm.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.


Section Opening.
Context (hedged : bool) (q_s : nat) (L : Locations)
  (c : raw_code (slh_message × slh_signature))
  (vc : ValidCode L slh_prefix c) (hs : fseparate L sim_locations).

Definition slh_pair_pick : raw_code ('nat × dspr.node) :=
  cand ← code_link c (slh_sim hedged q_s) ;; fors_pick_code cand.

Lemma slh_pair_pick_valid :
  ValidCode (unionm L sim_locations) (open_pre.I_prefix sim_T) slh_pair_pick.
Proof.
  have hi := fsubmapUr _ _ (fseparate_compat _ _ hs).
  apply: valid_bind.
  - apply: (valid_code_link_pt _ _ slh_prefix).
    + exact: valid_injectLocations (fsubmapUl _ _) vc.
    + move=> o a ho.
      exact: valid_injectLocations hi
        (valid_resolve _ _ _ _ _ _ (pack_valid (slh_sim hedged q_s)) ho).
  - move=> cand.
    apply: valid_injectLocations hi _.
    apply: valid_injectMap (fsub0map _) _.
    apply: valid_injectLocations (fors_pick_code_valid cand).
    rewrite /sim_locations. fmap_solve.
Qed.

Definition slh_pair_dspr :=
  open_pre_dspr.reduction sim_T slh_fors_leaf_class sim_p slh_fors_ts
    _ slh_pair_pick slh_pair_pick_valid.

Definition slh_pair_open_tcr :=
  open_pre_tcr.reduction sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
    sim_p slh_fors_ts _ slh_pair_pick slh_pair_pick_valid.

#[local] Open Scope ring_scope.

Definition slh_pair_open_cost :=
  dspr.AdvOf (fun b => dspr.DSPR_game sim_T shrincs_fors_dspr_encode
      slh_fors_leaf_class sim_p b) slh_pair_dspr +
  3 * AdvOf (smtcr.SMTCR_game sim_T slh_fors_leaf_class sim_p) slh_pair_open_tcr.

Lemma slh_pair_open_bound :
  fseparate L (open_pre.locations sim_T) ->
  dfst (Pr_code
    (candidate ← code_link slh_pair_pick (fors_open_pre true) ;;
     open_pre.check_body sim_T shrincs_fors_dspr_encode slh_fors_ts true
       candidate) empty_heap) true <= slh_pair_open_cost.
Proof.
  move=> ho.
  have hd : fseparate sim_locations (open_pre.locations sim_T).
  { rewrite /sim_locations /open_pre.locations. by fmap_solve. }
  have he : disj (1%fperm ∙ (open_pre.canonical_forger sim_T
      _ slh_pair_pick slh_pair_pick_valid : nom_package))
      (fors_open_pre true : nom_package).
  { rewrite rename_id -fseparate_disj.
    exact: fseparateUl ho hd. }
  have hc := canon_probability sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
    sim_p slh_fors_ts _ slh_pair_pick slh_pair_pick_valid true 1%fperm he.
  rewrite rename_id in hc.
  rewrite -hc -(open_pre.canonical_advantage sim_T shrincs_fors_dspr_encode
    slh_fors_leaf_class sim_p slh_fors_ts _ slh_pair_pick slh_pair_pick_valid).
  exact (open_pre_bound sim_T shrincs_fors_dspr_encode slh_fors_leaf_class
    sim_p slh_fors_ts shrincs_fors_dspr_encode_inj _ slh_pair_pick slh_pair_pick_valid).
Qed.

Lemma slh_pair_residual :
  fseparate L slh_cover_locations ->
  fseparate L (open_pre.locations sim_T) ->
  slh_pair_support hedged q_s c ->
  Pr' (slh_canonical_forger L c vc ∘ slh_strong_cover hedged q_s)%sep true <=
    slh_pair_open_cost.
Proof.
  move=> hd ho hpair.
  have he : disj (1%fperm ∙ (slh_canonical_forger L c vc : nom_package))
      (slh_strong_cover hedged q_s : nom_package).
  { by rewrite rename_id -fseparate_disj. }
  rewrite (slh_canonical_pr L c vc _ 1%fperm he) rename_id slh_measure_link.
  have hcheck : (fun cand => resolve (slh_strong_cover hedged q_s)
      (mkopsig slh_CHECK (slh_message × slh_signature) 'bool) cand) =
      slh_cover_check_body slh_strong_acc (fun a w => a && ~~ w).
  { apply: boolp.funext => x.
    by rewrite /slh_strong_cover /slh_cover_game /resolve /= coerce_kleisliE. }
  rewrite hcheck.
  apply: le_trans (slh_pair_cover_le hedged q_s L c vc hd
    (fseparateUr _ _ _ hs ho) hpair) _.
  rewrite -(fors_open_prob hedged q_s c).
  exact: slh_pair_open_bound ho.
Qed.

End Opening.
