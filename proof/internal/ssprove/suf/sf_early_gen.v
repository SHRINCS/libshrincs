(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_early_gen

    Reveal the seed after committing the entire schedule. The cached
    signatures and public roots are computed from the coupled keys.
    EVAL may pin the seed before GEN, just as in the original game. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_seed sf_chain sf_input sf_early sf_targets sf_early_sample sf_early_state.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque dBytes Th sf_early_inv r_compress_block.

Lemma sf_early_resolve_eval hash p b q :
  resolve (SMTCR_game shrincs_thf (sf_class hash) p b)
    (EVAL, (tweak × 'list ('word U8), bytes 16)) q =
  (#assert ~~ sf_class hash q.1 ;;
   ppo ← get (tcr_pp_loc shrincs_thf) ;;
   pp ← match ppo with
        | Some pp => ret pp
        | None => pp ← th_dPP shrincs_thf ;;
                  #put (tcr_pp_loc shrincs_thf) := Some pp ;; ret pp
        end ;;
   ret (Th pp q.1 q.2)).
Proof. by case: q => t m; rewrite /SMTCR_game /resolve /= coerce_kleisliE. Qed.

Definition sf_store sp sd pp kt : raw_code leaf_opening_public :=
  #put leaf_opening_st_loc := Some (pp, sp) ;;
  #put leaf_opening_keys_loc := kt ;;
  #put known_message_sd_loc := sd ;;
  #put known_message_cache_loc := known_message_cache shrincs_fxmss_sha256 sp pp sd kt ;;
  ret (pp, leaf_opening_roots shrincs_fxmss_sha256 sp pp kt).

Lemma sf_store_spec hash sp sd pp uss :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  size uss = size (shrincs_fxmss_schedule sp) -> all (fun us => size us == 32) uss ->
  let kt := leaf_blocks_keys (shrincs_fxmss_schedule sp) uss in
  let qs := sf_queries hash sp pp (shrincs_fxmss_schedule sp) uss in
  ⊢ ⦃ fun '(h0, h1) => r_compress_block pp true (unzip1 qs) (qmap_from 0 qs) (h0, h1) ⦄
    sf_store sp sd pp kt ≈ sf_store sp sd pp kt
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_early_inv hash (h0, h1) ⦄.
Proof.
  move=> hsp hlen huss kt qs.
  rewrite /sf_store.
  do 4 apply r_put_vs_put.
  apply r_ret => h0 h1.
  rewrite /set_rhs /set_lhs /=.
  move=> [a [[b [[c [[d [[e [[f [[g [[h [hp ->]] ->]] ->]] ->]] ->]] ->]] ->]] ->]].
  split; first by [].
  exact: sf_early_inv_finish hsp hlen huss hp.
Qed.

Lemma sf_early_gen_finish hash b sp sd pp :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  let G := SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash) b in
  ⊢ ⦃ fun '(h0, h1) => r_compress_block pp false [::] emptym (h0, h1) ⦄
    (kt ← shrincs_fxmss_sample_keys shrincs_fxmss_sha256 (shrincs_fxmss_schedule sp) ;;
     sf_store sp sd pp kt) ≈
    (kt ← code_link (sf_early_batch hash sp (shrincs_fxmss_schedule sp)) G ;;
     seed ← resolve G (GETPP, ('unit, bytes 16)) tt ;;
     sf_store sp sd seed kt)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_early_inv hash (h0, h1) ⦄.
Proof.
  move=> hsp G.
  apply: (sf_early_batch_spec hash (sf_budget hash) b sp pp
    (shrincs_fxmss_schedule sp) [::]).
  - exact: leaf_schedule_uniq.
  - by apply/allP => a ha.
  - rewrite add0n /sf_budget.
    apply: leq_mul; last exact: leqnn.
    by have := r_compress_targets_budget sp hsp; rewrite /r_compress_targets size_map.
  - move=> uss hlen huss; cbv zeta.
    apply: (r_compress_reveal_spec_class (sf_class hash)).
    exact: sf_store_spec hsp hlen huss.
Qed.

Lemma sf_early_gen_sim hash b sp sd :
  ⊢ ⦃ fun '(h0, h1) => sf_early_inv hash (h0, h1) ⦄
    sf_seed_gen sp sd ≈
    code_link (sf_early_gen hash sp sd)
      (SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash) b)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_early_inv hash (h0, h1) ⦄.
Proof.
  rewrite /sf_seed_gen /sf_early_gen.
  cbn [code_link].
  refine (r_get_vs_get_remember_rhs (pre := (sf_early_inv hash)) _).
  { move=> [h0 h1] /sf_early_invE [hi _].
    exact: hi leaf_opening_st_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
  }
  move=> sto.
  rewrite code_link_assertD.
  ssprove_sync => hsto.
  case: sto hsto => [st|] //= _.
  rewrite code_link_assertD.
  ssprove_sync => hsp.
  rewrite code_link_assertD.
  ssprove_sync => hsd.
  cbn [code_link].
  rewrite (sf_early_resolve_eval hash (sf_budget hash) b known_message_pin).
  eapply r_bind_assertD_rhs; first by case: hash.
  move=> _.
  sync_eq po0 po1.
  { move=> h0 h1 [[hi hp0] hp1].
    case: hi => hi hs.
    have he := sf_early_inv_seed_eq hash h0 h1 hi.
    rewrite /rem_inv /= in hp0 hp1.
    by rewrite hp0 hp1 in he.
  } move=> he; subst po1.
  case: po0 => [pp|].
  - cbn [bind].
    rewrite code_link_bind.
    cbn [code_link].
    rewrite bind_assoc.
    eapply rpre_weaken_rule; first exact: (sf_early_gen_finish hash b sp sd pp hsp).
    move=> h0 h1 [[[hi hs] hp0] hp1].
    have [hignore _] := sf_early_invE hash h0 h1 hi.
    apply: sf_early_inv_start hi _ hp0.
    rewrite (hignore leaf_opening_st_loc (ltac:(rewrite /r_compress_private; fmap_solve))).
    exact: hs.
  - change (th_dPP shrincs_thf) with (dBytes 16).
    remember (dBytes 16) as dn eqn:hdn.
    rewrite !bind_assoc.
    cbn [bind].
    fold @bind.
    rewrite !bind_assoc.
    eapply r_scheme_bind; first by rewrite hdn; exact: prog_valid.
    move=> pp.
    apply r_put_vs_put.
    rewrite hdn.
    rewrite code_link_bind.
    cbn [code_link].
    rewrite bind_assoc.
    eapply rpre_weaken_rule; first exact: (sf_early_gen_finish hash b sp sd pp hsp).
    move=> h0 h1 [h1' [[h0' [[[[hi hs] hp0] hp1] ->]] ->]].
    have [hignore _] := sf_early_invE hash h0' h1' hi.
    apply: sf_early_inv_pin hi _.
    rewrite (hignore leaf_opening_st_loc (ltac:(rewrite /r_compress_private; fmap_solve))).
    exact: hs.
Qed.

Lemma sf_early_eval_sim hash b (q : leaf_opening_eval_input) :
  ~~ sf_class hash q.1 ->
  ⊢ ⦃ fun '(h0, h1) => sf_early_inv hash (h0, h1) ⦄
    (pp ← prepared_leaf_seed ;; ret (Th pp q.1 q.2)) ≈
    resolve (SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash) b)
      (EVAL, (leaf_opening_eval_input, bytes 16)) q
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ sf_early_inv hash (h0, h1) ⦄.
Proof.
  move=> hq.
  rewrite /prepared_leaf_seed (sf_early_resolve_eval hash (sf_budget hash) b q).
  rewrite hq.
  cbn [assertD].
  sync_eq po0 po1.
  { move=> h0 h1 [[hi hp0] hp1].
    have he := sf_early_inv_seed_eq hash h0 h1 hi.
    rewrite /rem_inv /= in hp0 hp1.
    by rewrite hp0 hp1 in he.
  } move=> he; subst po1.
  case: po0 => [pp|].
  - cbn [bind].
    apply r_ret => h0 h1 [[hi _] _].
    by split.
  - change (th_dPP shrincs_thf) with (dBytes 16).
    remember (dBytes 16) as dn eqn:hdn.
    fold @bind.
    rewrite !bind_assoc.
    eapply r_scheme_bind; first by rewrite hdn; exact: prog_valid.
    move=> pp.
    apply r_put_vs_put.
    apply r_ret => h0 h1 [h1' [[h0' [[[hi hp0] hp1] ->]] ->]].
    split; first by [].
    have hs := sf_early_inv_no_seed hash h0' h1' hi hp0.
    have hb := sf_early_inv_pin hash pp h0' h1' hi hs.
    apply: sf_early_block_initial_inv hb _.
    by rewrite get_set_heap_neq.
Qed.
