(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_seed

    Move only the lazy public seed to the location used in the public
    SMTCR couplings. All keys, return values and opening tests agree. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.prepared leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_seed_locs : Locations :=
  [fmap leaf_opening_st_loc; prepared_leaf_pp_loc; leaf_opening_keys_loc;
    leaf_opening_slog_loc; known_message_sd_loc; known_message_cache_loc].

Definition sf_seed_gen (sp : shrincs_fxmss_structure) (sd :
  shrincs_fxmss_digest_table) :
    raw_code leaf_opening_public :=
  sto ← get leaf_opening_st_loc ;;
  #assert ~~ isSome sto ;;
  #assert shrincs_fxmss_structure_legal sp.1 sp.2 ;;
  #assert leaf_digest_total (shrincs_fxmss_schedule sp) sd ;;
  pp ← prepared_leaf_seed ;;
  kt ← shrincs_fxmss_sample_keys shrincs_fxmss_sha256 (shrincs_fxmss_schedule sp) ;;
  #put leaf_opening_st_loc := Some (pp, sp) ;;
  #put leaf_opening_keys_loc := kt ;;
  #put known_message_sd_loc := sd ;;
  #put known_message_cache_loc := known_message_cache shrincs_fxmss_sha256 sp pp sd kt ;;
  ret (pp, leaf_opening_roots shrincs_fxmss_sha256 sp pp kt).

#[export] Instance sf_seed_valid I : ValidCode sf_seed_locs I prepared_leaf_seed.
Proof. rewrite /prepared_leaf_seed; ssprove_valid; typeclasses eauto. Qed.

#[export] Instance sf_seed_gen_valid I sp sd :
  ValidCode sf_seed_locs I (sf_seed_gen sp sd).
Proof. rewrite /sf_seed_gen; ssprove_valid; typeclasses eauto. Qed.

#[export] Instance sf_seed_sign_valid I j :
  ValidCode sf_seed_locs I (known_message_sign_body j).
Proof. rewrite /known_message_sign_body; ssprove_valid. Qed.

#[export] Instance sf_seed_check_valid I gate q :
  ValidCode sf_seed_locs I (sf_known_check gate q).
Proof. rewrite /sf_known_check; ssprove_valid. Qed.

#[local] Arguments sf_seed_gen : simpl never.
#[local] Arguments known_message_sign_body : simpl never.
#[local] Arguments sf_known_check : simpl never.

Definition sf_seed_game (gate : sf_leaf_gate) : game I_known_message :=
  [package sf_seed_locs;
    [ known_message_gen ] : { shrincs_fxmss_structure × shrincs_fxmss_digest_table ~>
      leaf_opening_public }
      '(sp, sd) {
      sf_seed_gen sp sd
    };
    [ known_message_sign ] : { 'nat ~> 'option leaf_opening_signature } (j) {
      known_message_sign_body j
    };
    [ known_message_check ] : { leaf_opening_opening ~> 'bool } (q) {
      sf_known_check gate q
    };
    [ known_message_eval ] : { leaf_opening_eval_input ~> bytes 16 } (q) {
      pp ← prepared_leaf_seed ;;
      ret (shrincs_fxmss_hash_eval shrincs_fxmss_sha256 pp q.1 q.2)
    }
  ].

Definition sf_seed_private : Locations :=
  [fmap leaf_opening_pp_loc; prepared_leaf_pp_loc].

Definition sf_seed_inv : precond :=
  heap_ignore sf_seed_private ⋊
    rel_app [:: (lhs, leaf_opening_pp_loc); (rhs, prepared_leaf_pp_loc)]
      (fun x y => x = y).

Lemma sf_seed_same {B : choiceType} (c : raw_code B) :
  ValidCode [fmap leaf_opening_st_loc; leaf_opening_keys_loc;
    leaf_opening_slog_loc; known_message_sd_loc; known_message_cache_loc]
    [interface] c ->
  ⊢ ⦃ fun '(h0, h1) => sf_seed_inv (h0, h1) ⦄ c ≈ c
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_seed_inv (h0, h1) ⦄.
Proof.
  move=> vc; apply: r_code_stable.
  eapply code_stable_valid; first exact vc.
  - move=> l hl h0 h1 [hi _].
    apply: hi.
    by fmap_invert hl; rewrite /sf_seed_private; fmap_solve.
  - move=> l v hl.
    apply: put_pre_cond_conj; first exact: put_pre_cond_heap_ignore.
    apply: put_pre_cond_rel_app.
    by fmap_invert hl.
Qed.

Lemma sf_seed_sim :
  ⊢ ⦃ fun '(h0, h1) => sf_seed_inv (h0, h1) ⦄
    leaf_opening_seed shrincs_fxmss_sha256 ≈ prepared_leaf_seed
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_seed_inv (h0, h1) ⦄.
Proof.
  rewrite /leaf_opening_seed /prepared_leaf_seed.
  sync_eq po0 po1.
  { move=> h0 h1 [[[hi he] hp0] hp1].
    change (get_heap h0 leaf_opening_pp_loc = get_heap h1 prepared_leaf_pp_loc) in he.
    rewrite /rem_inv /= in hp0 hp1.
    by rewrite hp0 hp1 in he. }
  move=> he; subst po1; case: po0 => [pp|].
  - by apply r_ret => h0 h1 [[hi _] _].
  - change (shrincs_fxmss_public_seed_dist shrincs_fxmss_sha256) with (dBytes 16).
    eapply r_scheme_bind; first exact: prog_valid.
    move=> pp; apply r_put_vs_put.
    apply r_ret => h0 h1 [s1 [[s0 [[[[hi _] _] _] ->]] ->]].
    split; first by [].
    split.
    + apply: heap_ignore_set_l.
      * by apply: fhas_in; rewrite /sf_seed_private; fmap_solve.
      * apply: heap_ignore_set_r hi.
        by apply: fhas_in; rewrite /sf_seed_private; fmap_solve.
    + change (get_heap (set_heap s0 leaf_opening_pp_loc (Some pp)) leaf_opening_pp_loc =
        get_heap (set_heap s1 prepared_leaf_pp_loc (Some pp)) prepared_leaf_pp_loc).
      by rewrite !get_set_heap_eq.
Qed.

Lemma sf_seed_gen_sim sp sd :
  ⊢ ⦃ fun '(h0, h1) => sf_seed_inv (h0, h1) ⦄
    known_message_gen_body shrincs_fxmss_sha256 sp sd ≈ sf_seed_gen sp sd
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_seed_inv (h0, h1) ⦄.
Proof.
  rewrite /known_message_gen_body /sf_seed_gen.
  ssprove_sync.
  - move=> h0 h1 [hi _]; apply: hi.
    by rewrite /sf_seed_private; fmap_solve.
  - move=> sto.
    do 3 (ssprove_sync => ?).
    eapply r_bind with (mid := fun '(x0, h0) '(x1, h1) =>
      x0 = x1 /\ sf_seed_inv (h0, h1)); first exact: sf_seed_sim.
    move=> pp0 pp1.
    eapply (r_fact (pp0 = pp1) (fun h => pp0 = pp1 /\ sf_seed_inv h));
      first by move=> h0 h1 [].
    move=> ->.
    eapply rpre_weaken_rule; first apply: sf_seed_same.
    by move=> h0 h1 [].
Qed.

Lemma sf_seed_perfect gate :
  perfect I_known_message (sf_known gate) (sf_seed_game gate).
Proof.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ sf_seed_inv).
  - rewrite /sf_seed_inv; ssprove_invariant.
    by [].
  - move=> id S T arg has; fmap_invert has;
      rewrite /sf_known /sf_seed_game /resolve /= !coerce_kleisliE.
    + case: arg => sp sd; exact: sf_seed_gen_sim.
    + apply: sf_seed_same; rewrite /known_message_sign_body; ssprove_valid.
    + apply: sf_seed_same; rewrite /sf_known_check; ssprove_valid.
    + change (⊢ ⦃ fun '(h0, h1) => sf_seed_inv (h0, h1) ⦄
        (pp ← leaf_opening_seed shrincs_fxmss_sha256 ;; ret (Th pp arg.1 arg.2)) ≈
        (pp ← prepared_leaf_seed ;; ret (Th pp arg.1 arg.2))
        ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_seed_inv (h0, h1) ⦄).
      eapply r_bind with (mid := fun '(x0, h0) '(x1, h1) =>
        x0 = x1 /\ sf_seed_inv (h0, h1)); first exact: sf_seed_sim.
      move=> x0 x1; apply r_ret => h0 h1 [-> hi].
      by split.
Qed.
