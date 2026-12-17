(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_outer_forge

    Synchronize the shared verification lookup. The left game checks
    the exact payload predicate, the right game checks the strong WOTS+C
    predicate on the selected slot. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.outer_forge leaf.outer_sign leaf.outer_hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor
  sf_known sf_outer_check.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque shrincs_fxmss_sha256 leaf_outer_inv leaf_outer_rel shrincs_fxmss_lookup
  known_message_coll_filter sf_known sf_known_check leaf_ctx_case sf_anchored
  shrincs_fxmss_verify shrincs_fxmss_full_case.

Lemma sf_outer_forge_sim fresh cm sg :
  ⊢ ⦃ λ '(h0,h1), leaf_outer_inv (h0,h1) ⦄
    sf_local_check shrincs_fxmss_sha256 fresh true sf_anchored cm sg
    ≈ code_link (sf_ctx_forge fresh cm sg)
      (known_message_coll_filter ∘ sf_known sf_strong_gate)%pack
  ⦃ λ '(x,h0) '(y,h1), x = y /\ leaf_outer_inv (h0,h1) ⦄.
Proof.
  rewrite /sf_local_check /sf_check /sf_ctx_forge /sf_ctx_forge_query.
  cbn [bind code_link].
  refine (r_get_vs_get_remember_rhs (pre := leaf_outer_inv) _).
  - move=> [h0 h1] hi; apply: (leaf_outer_inv_get shrincs_fxmss_st_loc _ h0 h1 hi).
    by rewrite /leaf_outer_private; fmap_solve.
  - move=> sto; case: sto => [st|];
      last by cbn [isSome assertD fail bind code_link]; apply: r_fail_bind_rhs.
    cbn [isSome assertD bind getSome code_link].
    ssprove_sync.
    + apply: leaf_outer_inv_get.
      by rewrite /leaf_outer_private; fmap_solve.
    + move=> done; case: done;
        first by cbn [negb assertD fail bind code_link]; apply: r_fail_bind_rhs.
      cbn [negb assertD bind code_link].
      ssprove_sync.
      * apply: leaf_outer_inv_put; by [].
      * refine (r_get_vs_get_remember_rhs
          (pre := leaf_outer_inv ⋊ rem_rhs shrincs_fxmss_st_loc (Some st)) _).
        -- move=> [h0 h1] [hi _];
             apply: (leaf_outer_inv_get shrincs_fxmss_log_loc _ h0 h1 hi).
           by rewrite /leaf_outer_private; fmap_solve.
        -- move=> lg.
           eapply r_get_remember_lhs=> kt.
           refine (r_get_vs_get_remember_rhs _).
           ++ move=> [h0 h1] [[[hi _] _] _];
                apply: (leaf_outer_inv_get shrincs_fxmss_sd_loc _ h0 h1 hi).
              by rewrite /leaf_outer_private; fmap_solve.
           ++ move=> sd.
              refine (r_get_vs_get_remember_rhs _).
              ** move=> [h0 h1] [[[[hi _] _] _] _];
                   apply: (leaf_outer_inv_get shrincs_fxmss_rt_loc _ h0 h1 hi).
                 by rewrite /leaf_outer_private; fmap_solve.
              ** move=> rt.
                 eapply r_get_remember_rhs=> roots.
                 eapply rpre_weaken_rule with
                   (pre := fun '(h0,h1) =>
                     leaf_outer_forge_pre st kt sd rt lg roots (h0,h1)); last first.
                 --- (* The remembered heap values establish the forge precondition. *)
                     move=> h0 h1 [[[[[[hi hs] hl] hk] hd] hr] hroots].
                     split; first exact hi.
                     change (get_heap h1 shrincs_fxmss_st_loc = Some st /\ get_heap h0
                       shrincs_fxmss_keys_loc = kt /\
                       get_heap h1 shrincs_fxmss_sd_loc = sd /\ get_heap h1
                         shrincs_fxmss_rt_loc = rt /\
                       get_heap h1 shrincs_fxmss_log_loc = lg /\ get_heap h1
                         leaf_ctx_roots_loc = roots).
                     by repeat split.
                 --- case hm: (shrincs_fxmss_message_valid cm); last first.
                     +++ cbn [bind code_link];
                           apply: r_ret=> h0 h1 /leaf_outer_forge_preE[hi _]; by split.
                     +++ case hs: (shrincs_sf_parse sg) => [[[[z r] i] fsig]|]; last first.
                         *** cbn [bind code_link];
                               apply: r_ret=> h0 h1 /leaf_outer_forge_preE[hi _]; by split.
                         *** rewrite !code_link_bind (code_link_scheme _ _ _ _
                               (shrincs_fxmss_lookup_valid shrincs_fxmss_sha256
                                 [interface] _)) !bind_assoc.
                             eapply r_bind with (mid := fun '(x,h0) '(y,h1) =>
                               x = y /\ leaf_outer_forge_pre st kt sd rt lg roots (h0,h1)).
                             ---- apply: r_code_stable; exact: leaf_outer_forge_lookup.
                             ---- move=> md md'.
                                  apply rpre_hypothesis_rule=> u0 u1 [he hp]; subst md'.
                                  eapply rpre_weaken_rule with
                                    (pre := fun '(h0,h1) =>
                                      leaf_outer_forge_pre st kt sd rt lg roots (h0,h1)); last first.
                                  ++++ by move=> h0 h1 /= [-> ->].
                                  ++++ (* The parsed forgery agrees with the leaf-context check. *)
                                       cbn [bind code_link].
                                       have ht := sf_outer_tail fresh st kt sd rt lg
                                         roots cm sg r (z,i) md fsig hm.
                                       rewrite /sf_outer_left /sf_outer_right in ht.
                                       case: (shrincs_fxmss_verify shrincs_fxmss_sha256
                                         st.1.1.1 st.1.2 (z,i) fsig md &&
                                         fresh lg cm sg && ~~ ((md \in codomm sd) &&
                                         (getm rt ((z,i),shrincs_fxmss_bound_message cm)
                                           != Some r))) ht;
                                         last by cbn [code_link bind].
                                       case: (leaf_ctx_case st roots (z,i) md fsig)
                                         => [[p x y|p xy node|p node|]|];
                                         cbn [code_link bind];
                                         rewrite ?sf_known_link_check ?bind_ret; by [].
Qed.
