(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.theorem

    The attempted-message reductions run behind routers that log the
    returned signatures. The fresh-message part uses the original EU-CMA
    reductions. Each part charges the two shared PRFs once. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.canonical
  games.static_batch games.static_pre_batch.
From mathcomp Require Import reals distr.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params instance
  leaf.known_message_game leaf.known_message leaf.uniform.
From Shrincs.internal.ssprove.slh Require Import params games wots.pk_hop
  fors.sim_reduction fors.forger_form fors.cover fors.branch fors.branch_accept
  fors.roots_hop fors.leaf_hop fors.tree_hop_ok fors.filtered_pr
  fors.ideal_filtered fors.sim_data fors.real_split ud.games ud.base ud.wf ud.reduction ud.final
  ud.pre ud.ptcr ud.pwit ud.pfresh ud.gen_ideal ud.wots_branch ud.model ud.tables.
From Shrincs.internal.ssprove.slh.sampling Require Import filter hop.
From Shrincs.internal.ssprove.shrincs Require Import
  prf.experiment prf.schedule theorem.
From Shrincs.internal.ssprove.suf Require Import games instances prf_games same
  sf_games sf_router sf_history sf_known sf_tree sf_paired sf_tree_bound
  sf_input sf_early sf_prepared sf_reductions sf_bound.
From Shrincs.internal.ssprove.suf.grind Require Import instances.
From Shrincs.internal.ssprove.suf.sl Require Import
  recheck router tcr ud world wots rigid cases candidate charge ladder
  separation opening bound public.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Reductions.
Context (hedged : bool) (q_s q_h : nat).
Let f := same_fresh (shrincs_rom_scheme hedged).

Definition shrincs_R_same_prf :=
  shrincs_logged_R_prf f hedged q_s q_h true.
Definition shrincs_R_same_prf_msg :=
  shrincs_logged_R_prf_msg f hedged q_s q_h true.

(* ------------------------------------------------------------------ *)
(** ** Stateful reductions *)

Let Q := shrincs_fxmss_resources_of q_s q_h.
Let P := shrincs_fxmss_sha256.
Let R := shrincs_R_logged_stateful f hedged q_s q_h.

Definition shrincs_R_same_sf_tree : nom_package :=
  R ∘ sf_R_tree P Q sf_forwarded (sf_distinct P) (sf_selected false).

Definition shrincs_R_same_sf_tree_binding : nom_package :=
  R ∘ sf_R_tree P Q sf_forwarded sf_tree_first (sf_selected true).

Definition shrincs_R_same_sf_paired : nom_package :=
  R ∘ sf_R_paired P Q sf_forwarded sf_tree_second sf_all.

Let leaf (C : nom_package) : nom_package :=
  R ∘ sf_R_known Q sf_forwarded ∘ known_message_coll_filter ∘ C.

Definition shrincs_R_same_sf_early_compress := leaf (sf_R_early false).
Definition shrincs_R_same_sf_early_chain := leaf (sf_R_early true).

Definition shrincs_R_same_sf_ud s :=
  leaf (sf_C_roots sf_new_input ∘ R_leaf_prepared_ud s).

Definition shrincs_R_same_sf_grind := leaf (sf_R_grind sf_new_input).
Definition shrincs_R_same_sf_compress := leaf (sf_R_compress sf_new_input).
Definition shrincs_R_same_sf_chain_tcr := leaf (sf_R_chain_tcr sf_new_input).
Definition shrincs_R_same_sf_chain_pre := leaf (sf_R_chain_pre sf_new_input).

(* ------------------------------------------------------------------ *)
(** ** Stateless reductions *)

Let S := shrincs_sl_router hedged q_s q_h.

(** The two TCR reductions at each stage split on the projected log. *)
Definition shrincs_R_same_sl_compress (old : bool) : nom_package :=
  S ∘ slh_tcr_with (if old then slh_old_input else slh_new_input)
    pk_hop pk_hop_ok hedged q_s slh_k0.

Definition shrincs_R_same_sl_tree (old : bool) : nom_package :=
  S ∘ slh_tcr_with (if old then slh_old_input else slh_new_input)
    slh_strong_tree slh_strong_tree_ok hedged q_s (slh_hybrid pk_hop slh_k0 false).

Definition shrincs_R_same_sl_chain_tcr : nom_package :=
  S ∘ slh_ptcr_with slh_allow_repeat ptcr_hop ptcr_hop_ok hedged q_s slh_wots_K2.

Definition shrincs_R_same_sl_chain_pre : nom_package :=
  S ∘ slh_pre_with slh_allow_repeat pcand hedged q_s slh_wots_K1 ∘
    R_batch_pre shrincs_thf ud_pin ud_fqueries.

Definition shrincs_R_same_sl_ud_final : nom_package :=
  S ∘ slh_world_red slh_allow_repeat hedged q_s slh_wf_view_filter ∘
    R_batch_ud shrincs_thf ud_pin ud_fqueries.

Definition shrincs_R_same_sl_ud s : nom_package :=
  S ∘ slh_position_red slh_allow_repeat hedged q_s s slh_wf_view_filter ∘
    R_batch_ud shrincs_thf ud_pin (ud_queries s).

Definition shrincs_R_same_fors_roots (old : bool) : nom_package :=
  S ∘ slh_tcr_with (if old then slh_old_input else slh_new_input)
    slh_fors_roots_hop slh_fors_roots_hop_ok hedged q_s (slh_k2 slh_strong_k1).

Definition shrincs_R_same_fors_leaf_tcr (old : bool) : nom_package :=
  S ∘ slh_tcr_with (if old then slh_old_input else slh_new_input)
    slh_fors_leaf_hop slh_fors_leaf_hop_ok hedged q_s (slh_k3 slh_strong_k1).

Definition shrincs_R_same_sl_chain_binding : nom_package :=
  S ∘ slh_tcr_with slh_allow_repeat slh_strong_chain slh_strong_chain_ok
    hedged q_s (slh_k4 slh_strong_k1).

Definition shrincs_R_same_itsr : nom_package :=
  S ∘ slh_itsr_reduction slh_strong_acc hedged q_s.

Context (LA : Locations) (c : raw_code (shrincs_message × shrincs_signature))
  (vc : ValidCode LA (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c).

Definition shrincs_R_same_fors_dspr :=
  slh_pair_dspr hedged q_s _ _ (shrincs_sl_body_valid hedged q_s q_h LA c vc)
    (shrincs_sl_sim_sep LA).

Definition shrincs_R_same_fors_open_tcr :=
  slh_pair_open_tcr hedged q_s _ _ (shrincs_sl_body_valid hedged q_s q_h LA c vc)
    (shrincs_sl_sim_sep LA).

End Reductions.

(* ------------------------------------------------------------------ *)
(** ** Composition *)

Lemma shrincs_suf_regroup (V : zmodType)
    (eu k m co re tr tb pa ec eh u g c t p
     pk pk' ht ht' tc pr fin legs ro ro' l l' ch it ds op : V) :
  eu + k + m + co + re + tr + tb + pa + ec + eh + u + g + c + t + p +
    pk + pk' + ht + ht' + tc + pr + fin + legs + ro + ro' + l + l' + ch +
    it + ds + op =
  eu + (k + m + (co + re + tr + tb + pa + ec + eh + u + g + c + t + p) +
    (pk + pk' + (ht + ht' + (tc + pr + fin + legs +
      (ro + ro' + (l + l' + (ch + (it + (ds + op))))))))).
Proof. by rewrite !addrA. Qed.

Theorem shrincs_suf_reduction hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  AdvOf (shrincs_suf_game hedged q_s q_h) A
  <= shrincs_eucma_bound hedged q_s q_h LA c vc
   + AdvOf (prf.PRF_game shrincs_khf_prf
              (2 ^ 64 * wots_c_chain_count +
                 (slh_wots_count * 35 + slh_fors_secret_count))%nat)
       (A ∘ shrincs_R_same_prf hedged q_s q_h)
   + AdvOf (prf.PRF_game shrincs_khf_prf_msg q_s)
       (A ∘ shrincs_R_same_prf_msg hedged q_s q_h)
   + ((2 ^ 64)%nat)%:R * ((q_h + 1)%:R / ((2 ^ 256)%nat)%:R)
   + (q_h + q_s + 1)%:R / ((2 ^ 128)%nat)%:R
   + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
       (A ∘ shrincs_R_same_sf_tree hedged q_s q_h)
   + AdvOf (fxmss_tree_game (2 ^ 64 - 1))
       (A ∘ shrincs_R_same_sf_tree_binding hedged q_s q_h)
   + AdvOf (fxmss_tcrx_game (2 ^ 65 - 1))
       (A ∘ shrincs_R_same_sf_paired hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
       (A ∘ shrincs_R_same_sf_early_compress hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
       (A ∘ shrincs_R_same_sf_early_chain hedged q_s q_h)
   + \sum_(0 <= s < wots_c_w.-2)
       AdvOf (SMUD_game shrincs_thf wots_c_hash_class
                (2 ^ 64 * wots_c_chain_count))
         (A ∘ shrincs_R_same_sf_ud hedged q_s q_h s)
   + AdvOf (fxmss_grind_strong_game (2 ^ 64))
       (A ∘ shrincs_R_same_sf_grind hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64))
       (A ∘ shrincs_R_same_sf_compress hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * (wots_c_chain_count * wots_c_w)))
       (A ∘ shrincs_R_same_sf_chain_tcr hedged q_s q_h)
   + AdvOf (SMPRE_game shrincs_thf wots_c_hash_class
              (2 ^ 64 * wots_c_chain_count))
       (A ∘ shrincs_R_same_sf_chain_pre hedged q_s q_h)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
       (A ∘ shrincs_R_same_sl_compress hedged q_s q_h false)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_pk_class slh_wots_count)
       (A ∘ shrincs_R_same_sl_compress hedged q_s q_h true)
   + AdvOf (SMTCR_game shrincs_thf slh_tree_class
              (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
       (A ∘ shrincs_R_same_sl_tree hedged q_s q_h false)
   + AdvOf (SMTCR_game shrincs_thf slh_tree_class
              (2 ^ 46 * 10 * 2 * 2 ^ 13)%nat)
       (A ∘ shrincs_R_same_sl_tree hedged q_s q_h true)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_same_sl_chain_tcr hedged q_s q_h)
   + AdvOf (SMPRE_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_same_sl_chain_pre hedged q_s q_h)
   + AdvOf (SMUD_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_same_sl_ud_final hedged q_s q_h)
   + \sum_(0 <= s < 15)
       AdvOf (SMUD_game shrincs_thf (slh_wots_position_class s)
                (slh_wots_count * 35)%nat)
         (A ∘ shrincs_R_same_sl_ud hedged q_s q_h s)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
       (A ∘ shrincs_R_same_fors_roots hedged q_s q_h false)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_roots_class (2 ^ 45)%nat)
       (A ∘ shrincs_R_same_fors_roots hedged q_s q_h true)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
              slh_fors_secret_count)
       (A ∘ shrincs_R_same_fors_leaf_tcr hedged q_s q_h false)
   + AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
              slh_fors_secret_count)
       (A ∘ shrincs_R_same_fors_leaf_tcr hedged q_s q_h true)
   + AdvOf (SMTCR_game shrincs_thf slh_wots_chain_class
              (slh_wots_count * 35 * 15)%nat)
       (A ∘ shrincs_R_same_sl_chain_binding hedged q_s q_h)
   + AdvOf (shrincs_itsr_game q_s)
       (A ∘ shrincs_R_same_itsr hedged q_s q_h)
   + dspr.AdvOf (shrincs_fors_dspr_game slh_fors_secret_count)
       (shrincs_R_same_fors_dspr hedged q_s q_h LA c vc)
   + 3 * AdvOf (SMTCR_game shrincs_thf slh_fors_leaf_class
                  slh_fors_secret_count)
           (shrincs_R_same_fors_open_tcr hedged q_s q_h LA c vc).
Proof.
  cbv zeta.
  rewrite shrincs_suf_regroup.
  eapply le_trans; first exact: (shrincs_suf_post_prf_bound hedged q_s q_h LA c vc).
  apply: lerD; first exact: lexx.
  apply: lerD.
  - apply: lerD; first by rewrite shrincs_prf_budget_eq.
    have hs := shrincs_same_stateful_bound hedged q_s q_h LA c vc.
    rewrite -shrincs_sf_ud_budget in hs.
    exact hs.
  - eapply le_trans; first exact: (shrincs_same_sl_public hedged q_s q_h LA c vc).
    have link (G H U V W : nom_package) :
        Adv G H ((U ∘ V) ∘ W) <= Adv G H (U ∘ V ∘ W).
    { by rewrite sep_link_assoc. }
    have batch (G H U V W X : nom_package) :
        Adv G H (((U ∘ V) ∘ W) ∘ X) <= Adv G H (U ∘ V ∘ W ∘ X).
    { rewrite (sep_link_assoc U V (W ∘ X)).
      exact: link. }
    do 2 (apply: lerD; first by apply: lerD; exact: link).
    apply: lerD.
    + apply: lerD; last by apply: ler_sum_nat => s _; exact: batch.
      apply: lerD; last exact: batch.
      apply: lerD; [exact: link | exact: batch].
    + do 2 (apply: lerD; first by apply: lerD; exact: link).
      do 2 (apply: lerD; first exact: link).
      exact: lexx.
Qed.
