(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_chain_tcr

    Submit extracted chain collisions for the filtered prepared
    opening. The target table and simulator invariant are unchanged. *)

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

Local Opaque Th dBytes r_chain_tcr_inv sf_verdict prepared_leaf_forged_ends
  prepared_leaf_chain_decision r_chain_tcr_offset.

Section Check.
Context (gate : sf_test).

Lemma sf_chain_tcr_check_verdict b sp pp a md entry mw :
  sf_verdict gate (if b then 2 else 3) sp pp a md entry mw =
  if sf_verdict gate 2 sp pp a md entry mw then
    if prepared_leaf_chain_decision sp pp a md entry mw is Some _ then b else true
  else false.
Proof.
  case: b.
  - by case: (sf_verdict gate 2 sp pp a md entry mw);
      case: (prepared_leaf_chain_decision sp pp a md entry mw).
  - rewrite -sf_verdict_chain.
    by case: (sf_verdict gate 2 sp pp a md entry mw);
      case: (prepared_leaf_chain_decision sp pp a md entry mw).
Qed.

Lemma sf_chain_tcr_check_sim b q :
  ⊢ ⦃ fun '(h0, h1) => r_chain_tcr_inv (h0, h1) ⦄
    sf_prepared_check gate (if b then 2 else 3) q ≈ code_link (sf_chain_tcr_check gate q)
      (SMTCR_game shrincs_thf wots_c_hash_class r_chain_tcr_budget b)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ r_chain_tcr_inv (h0, h1) ⦄.
Proof.
  rewrite /sf_prepared_check /sf_chain_tcr_check.
  cbn [code_link].
  refine (r_get_vs_get_remember_rhs (pre := r_chain_tcr_inv) _).
  - move=> [h0 h1] /r_chain_tcr_invE [hi _].
    exact: hi prepared_leaf_st_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
  - move=> sto.
    rewrite code_link_assertD.
    ssprove_sync => hsto.
    case: sto hsto => [st|] //= hsto.
    rewrite code_link_assertD.
    ssprove_sync => hj.
    cbn [code_link].
    refine (r_get_vs_get_remember_rhs
      (pre := r_chain_tcr_inv ⋊ rem_rhs prepared_leaf_st_loc (Some st)) _).
    + move=> [h0 h1] [/r_chain_tcr_invE [hi _] _].
      exact: hi prepared_leaf_entries_loc (ltac:(rewrite /r_compress_private;
        fmap_solve)).
    + move=> entries.
      refine (r_get_vs_get_remember_rhs
        (pre := r_chain_tcr_inv ⋊ rem_rhs prepared_leaf_st_loc (Some st) ⋊
          rem_rhs prepared_leaf_entries_loc entries) _).
      * move=> [h0 h1] [[/r_chain_tcr_invE [hi _] _] _].
        exact: hi prepared_leaf_sd_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
      * move=> sd.
        cbn [code_link].
        case: st hsto hj => pp sp hsto hj.
        cbn [fst snd].
        set a := leaf_coord_at sp q.1.
        set md := leaf_committed_digest sd a.
        set entry := nth prepared_leaf_default entries q.1.
        rewrite sf_chain_tcr_check_verdict.
        case hv: (sf_verdict gate 2 sp pp a md entry q.2).
        -- case hd: (prepared_leaf_chain_decision sp pp a md entry q.2) => [[jc u]|].
           ++ cbn [code_link].
              rewrite bind_ret r_compress_resolve_check_class.
              eapply (r_get_rhs_pin tcr_rev_loc true).
              { move=> h0 h1 hp.
                have [uss [_ _ _ _ [_ [_ [_ [hr _]]]]]] :=
                  r_chain_tcr_inv_ready pp sp sd entries h0 h1 hp.
                exact: hr. }
              cbv beta iota.
              cbn [assertD].
              case: b; cbn [andb].
              ** (* The real game finds the extracted collision in its target table. *)
                 eapply r_get_remember_rhs => tg.
                 eapply (r_fact (exists t m0,
                   [/\ getm tg (r_chain_tcr_offset sp pp sd q.1 + jc)%N = Some (t, m0),
                     tval u != m0 & Th pp t (tval u) = Th pp t m0])).
                 { move=> h0 h1 [hp htg].
                   have [uss [hsp hlen huss he hb]] :=
                     r_chain_tcr_inv_ready pp sp sd entries h0 h1 hp.
                   have [_ [_ [_ [_ [_ hmap]]]]] := hb.
                   change (get_heap h1 (tcr_tgts_loc shrincs_thf) = tg) in htg.
                   rewrite -htg hmap.
                   have hv' := hv; have hd' := hd.
                   rewrite /entry he in hv' hd'.
                   exact: sf_chain_tcr_table_collision hsp hlen huss hj hv' hd'. }
                 move=> [t [m0 [ht hne hcol]]].
                 rewrite ht.
                 eapply (r_get_rhs_pin (tcr_pp_loc shrincs_thf) (Some pp)).
                 { move=> h0 h1 [hp htg].
                   have [uss [_ _ _ _ [_ [_ [hr _]]]]] :=
                     r_chain_tcr_inv_ready pp sp sd entries h0 h1 hp.
                   exact: hr. }
                 cbn [bind].
                 rewrite hne hcol eqxx.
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

End Check.
