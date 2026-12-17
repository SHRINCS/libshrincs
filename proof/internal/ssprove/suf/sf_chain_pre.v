(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_chain_pre

    Submit extracted preimages at stage three. At stage four every
    opening fails, even if the signer found no admissible counter. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules
  toolkit.batch_map toolkit.hop_tactics chain.core chain.target_loops chain.tcr_extra
  chain.pre_loops chain.pre_terminal.
From Shrincs.internal.ssprove.suf.grind Require Import experiment instances.
From Shrincs.internal.ssprove.wots Require Import params scheme games hop.intermediates
  hop.chain_common hop.compress analysis.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.chain_pre.reduction leaf.chain_pre.sampling leaf.chain_pre.hop
  leaf.grind.reduction leaf.grind.sampling leaf.grind.hop
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_inner sf_reductions sf_witness.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque Th dBytes r_chain_pre_inv sf_verdict prepared_leaf_forged_ends
  prepared_leaf_pre_decision r_chain_pre_offset.

Section Check.
Context (gate : sf_test).

Lemma sf_chain_pre_check_verdict b sp pp a md entry mw :
  sf_verdict gate (if b then 3 else 4) sp pp a md entry mw =
  if sf_verdict gate 3 sp pp a md entry mw then
    if prepared_leaf_pre_decision sp pp a md entry mw is Some _ then b else true
  else false.
Proof.
  case: b.
  - by case: (sf_verdict gate 3 sp pp a md entry mw);
      case: (prepared_leaf_pre_decision sp pp a md entry mw).
  - rewrite -sf_verdict_preimage.
    by case: (sf_verdict gate 3 sp pp a md entry mw);
      case: (prepared_leaf_pre_decision sp pp a md entry mw).
Qed.

Lemma sf_chain_pre_check_sim b q :
  ⊢ ⦃ fun '(h0, h1) => r_chain_pre_inv (h0, h1) ⦄
    sf_prepared_check gate (if b then 3 else 4) q ≈ code_link (sf_chain_pre_check gate q)
      (SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget b)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ r_chain_pre_inv (h0, h1) ⦄.
Proof.
  rewrite /sf_prepared_check /sf_chain_pre_check.
  cbn [code_link].
  refine (r_get_vs_get_remember_rhs (pre := r_chain_pre_inv) _).
  - move=> [h0 h1] /r_chain_pre_invE [hi _].
    exact: hi prepared_leaf_st_loc (ltac:(rewrite /r_chain_pre_private; fmap_solve)).
  - move=> sto.
    rewrite code_link_assertD.
    ssprove_sync => hsto.
    case: sto hsto => [st|] //= hsto.
    rewrite code_link_assertD.
    ssprove_sync => hj.
    cbn [code_link].
    refine (r_get_vs_get_remember_rhs
      (pre := r_chain_pre_inv ⋊ rem_rhs prepared_leaf_st_loc (Some st)) _).
    + move=> [h0 h1] [/r_chain_pre_invE [hi _] _].
      exact: hi prepared_leaf_entries_loc (ltac:(rewrite /r_chain_pre_private;
        fmap_solve)).
    + move=> entries.
      refine (r_get_vs_get_remember_rhs
        (pre := r_chain_pre_inv ⋊ rem_rhs prepared_leaf_st_loc (Some st) ⋊
          rem_rhs prepared_leaf_entries_loc entries) _).
      * move=> [h0 h1] [[/r_chain_pre_invE [hi _] _] _].
        exact: hi prepared_leaf_sd_loc (ltac:(rewrite /r_chain_pre_private;
          fmap_solve)).
      * move=> sd.
        cbn [code_link].
        case: st hsto hj => pp sp hsto hj.
        cbn [fst snd].
        set a := leaf_coord_at sp q.1.
        set md := leaf_committed_digest sd a.
        set entry := nth prepared_leaf_default entries q.1.
        rewrite sf_chain_pre_check_verdict.
        case hv: (sf_verdict gate 3 sp pp a md entry q.2).
        -- case hd: (prepared_leaf_pre_decision sp pp a md entry q.2) => [[jc u]|].
           ++ cbn [code_link].
              rewrite bind_ret r_chain_pre_resolve_check.
              eapply (r_get_rhs_pin pre_rev_loc true).
              { move=> h0 h1 hp.
                have [uss [_ _ _ _ [_ [_ [_ [hr _]]]]]] :=
                  r_chain_pre_inv_ready pp sp sd entries h0 h1 hp.
                exact: hr. }
              cbv beta iota.
              cbn [assertD].
              case: b; cbn [andb].
              ** (* The real game finds the extracted preimage in its target table. *)
                 eapply r_get_remember_rhs => tg.
                 eapply (r_fact (exists t m0,
                   getm tg (r_chain_pre_offset sp pp sd q.1 + jc)%N = Some (t, m0) /\
                     Th pp t (tval u) = Th pp t m0)).
                 { move=> h0 h1 [hp htg].
                   have [uss [hsp hlen huss he hb]] :=
                     r_chain_pre_inv_ready pp sp sd entries h0 h1 hp.
                   have [_ [_ [_ [_ [_ hmap]]]]] := hb.
                   change (get_heap h1 (pre_tgts_loc shrincs_thf) = tg) in htg.
                   rewrite -htg hmap.
                   have hv' := hv; have hd' := hd.
                   rewrite /entry he in hv' hd'.
                   exact: sf_chain_pre_table_preimage hsp hlen huss hj hv' hd'. }
                 move=> [t [m0 [ht hcol]]].
                 rewrite ht.
                 eapply (r_get_rhs_pin (pre_pp_loc shrincs_thf) (Some pp)).
                 { move=> h0 h1 [hp htg].
                   have [uss [_ _ _ _ [_ [_ [hr _]]]]] :=
                     r_chain_pre_inv_ready pp sp sd entries h0 h1 hp.
                   exact: hr. }
                 cbn [bind].
                 rewrite hcol eqxx.
                 apply r_ret => h0 h1 [[[[hi _] _] _] _].
                 by split.
              ** apply r_ret => h0 h1 [[[hi _] _] _].
                 by split.
           ++ cbn [code_link].
              apply r_ret => h0 h1 [[[hi _] _] _].
              by split.
        -- cbn [code_link].
           apply r_ret => h0 h1 [[[hi _] _] _].
           by split.
Qed.

Lemma sf_chain_pre_check_zero q :
  ⊢ ⦃ fun '(h0, h1) => r_chain_pre_inv (h0, h1) ⦄
    sf_prepared_check gate 4 q ≈ code_link (r_chain_pre_false_check q)
      (SMPRE_game shrincs_thf wots_c_hash_class r_chain_pre_budget false)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ r_chain_pre_inv (h0, h1) ⦄.
Proof.

  rewrite /sf_prepared_check /r_chain_pre_false_check.
  cbn [code_link].
  refine (r_get_vs_get_remember_rhs (pre := r_chain_pre_inv) _).
  - move=> [h0 h1] /r_chain_pre_invE [hi _].
    exact: hi prepared_leaf_st_loc (ltac:(rewrite /r_chain_pre_private; fmap_solve)).
  - move=> sto.
    rewrite code_link_assertD.
    ssprove_sync => hsto.
    case: sto hsto => [st|] //= hsto.
    rewrite code_link_assertD.
    ssprove_sync => hj.
    cbn [code_link].
    refine (r_get_vs_get_remember_rhs
      (pre := r_chain_pre_inv ⋊ rem_rhs prepared_leaf_st_loc (Some st)) _).
    + move=> [h0 h1] [/r_chain_pre_invE [hi _] _].
      exact: hi prepared_leaf_entries_loc (ltac:(rewrite /r_chain_pre_private;
        fmap_solve)).
    + move=> entries.
      refine (r_get_vs_get_remember_rhs
        (pre := r_chain_pre_inv ⋊ rem_rhs prepared_leaf_st_loc (Some st) ⋊
          rem_rhs prepared_leaf_entries_loc entries) _).
      * move=> [h0 h1] [[/r_chain_pre_invE [hi _] _] _].
        exact: hi prepared_leaf_sd_loc (ltac:(rewrite /r_chain_pre_private;
          fmap_solve)).
      * (* The terminal prepared-leaf verdict is false for the sampled entries. *)
        move=> sd.
        cbn [code_link].
        case: st hsto hj => pp sp hsto hj.
        cbn [fst snd].
        set a := leaf_coord_at sp q.1.
        set md := leaf_committed_digest sd a.
        set entry := nth prepared_leaf_default entries q.1.
        apply r_ret => h0 h1 hp.
        split; last by case: hp => [[[hi _] _] _].
        have [uss [hsp hlen huss he hb]] :=
          r_chain_pre_inv_ready pp sp sd entries h0 h1 hp.
        have hi' : q.1 < shrincs_fxmss_leaf_count sp.1 sp.2.
        { by rewrite -(leaf_schedule_length sp hsp). }
        have hn := leaf_schedule_nth sp q.1 hsp hi'.
        have hus : size (nth [::] uss q.1) = 32.
        { apply/eqP; apply: (allP huss).
          apply: mem_nth; by rewrite hlen. }
        rewrite /entry he (r_chain_pre_entries_nth _ _ _ _ _ _ hlen hj) hn.
        exact: sf_chain_pre_terminal_zero hus.
Qed.

End Check.
