(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_compress

    Compress the candidate chain endpoints at stage one. A changed
    vector is submitted to the PK SMTCR challenger. *)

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

Local Opaque Th dBytes r_compress_inv sf_verdict prepared_leaf_forged_ends.

Section Check.
Context (gate : sf_test).

Lemma sf_compress_decision b sp pp a md entry mw :
  let v := sf_verdict gate 1 sp pp a md entry mw in
  let ends := prepared_leaf_forged_ends sp pp a mw in
  let t := shrincs_fxmss_pk_tweak a in
  (if v && (ends != entry.1.2) then
    b && ((r_compress_encode ends != r_compress_encode entry.1.2) &&
      (Th pp t (r_compress_encode ends) == Th pp t (r_compress_encode entry.1.2)))
   else v) = sf_verdict gate (if b then 1 else 2) sp pp a md entry mw.
Proof.
  case: b; first exact: sf_compress_real_check_decision.
  exact: sf_compress_ideal_check_decision.
Qed.

Lemma sf_compress_check_sim b q :
  ⊢ ⦃ fun '(h0, h1) => r_compress_inv (h0, h1) ⦄
    sf_prepared_check gate (if b then 1 else 2) q ≈ code_link (sf_compress_check gate q)
      (SMTCR_game shrincs_thf wots_c_pk_class (2 ^ 64) b)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ r_compress_inv (h0, h1) ⦄.
Proof.
  rewrite /sf_prepared_check /sf_compress_check.
  cbn [code_link].
  refine (r_get_vs_get_remember_rhs (pre := r_compress_inv) _).
  - move=> [h0 h1] /r_compress_invE [hi _].
    exact: hi prepared_leaf_st_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
  - move=> sto.
    rewrite code_link_assertD.
    ssprove_sync=> hsto.
    case: sto hsto => [st|] //= hsto.
    rewrite code_link_assertD.
    ssprove_sync=> hj.
    cbn [code_link].
    refine (r_get_vs_get_remember_rhs (pre := r_compress_inv ⋊ rem_rhs prepared_leaf_st_loc
      (Some st)) _).
    + move=> [h0 h1] [/r_compress_invE [hi _] _].
      exact: hi prepared_leaf_entries_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
    + move=> entries.
      ssprove_sync.
      * move=> h0 h1 /r_compress_invE [hi _].
        exact: hi prepared_leaf_sd_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
      * move=> sd.
        cbn [code_link].
        case: st hsto hj => pp sp hsto hj.
        have hready h0 h1 :
          (r_compress_inv ⋊ rem_rhs prepared_leaf_st_loc (Some (pp, sp)) ⋊
            rem_rhs prepared_leaf_entries_loc entries) (h0, h1) ->
          r_compress_block pp true (r_compress_targets sp)
            (r_compress_record 0 emptym (shrincs_fxmss_schedule sp) entries) (h0, h1) /\
          shrincs_fxmss_structure_legal sp.1 sp.2 /\
          size entries = size (shrincs_fxmss_schedule sp).
        { move=> [[/r_compress_invE [hi [he hr]] hs] hc].
          have hs0 := hi prepared_leaf_st_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
          have hc0 := hi prepared_leaf_entries_loc (ltac:(rewrite /r_compress_private;
            fmap_solve)).
          change (get_heap h1 prepared_leaf_st_loc = Some (pp, sp)) in hs.
          change (get_heap h1 prepared_leaf_entries_loc = entries) in hc.
          rewrite hs0 hs hc0 hc in hr.
          move: hr => [hp [hv [hw [hlen [ht hlegal]]]]].
          split; last by split.
          split; first exact: hi.
          split; first exact: hp.
          split; first by rewrite -he.
          by repeat split.
        } cbn [fst snd].
        rewrite -sf_compress_decision.
        cbv zeta.
        case htest: (sf_verdict gate _ _ _ _ _ _ _ && _).
        -- cbn [code_link].
           rewrite bind_ret r_compress_resolve_check.
           eapply (r_get_rhs_pin tcr_rev_loc true).
           { move=> h0 h1 hp.
             have [[_ [_ [_ [hr _]]]] _] := hready h0 h1 hp.
             exact: hr.
           } cbv beta iota.
           cbn [assertD].
           case: b; cbn [andb].
           ++ eapply (r_get_rhs_pin (tcr_tgts_loc shrincs_thf) (r_compress_record 0 emptym
                (shrincs_fxmss_schedule sp) entries)).
              { move=> h0 h1 hp.
                have [[_ [_ [_ [_ [_ ht]]]]] _] := hready h0 h1 hp.
                exact: ht.
              } cbv beta iota.
              eapply (r_fact (getm (r_compress_record 0 emptym
                (shrincs_fxmss_schedule sp) entries) q.1 =
                Some (shrincs_fxmss_pk_tweak (leaf_coord_at sp q.1),
                  r_compress_encode (nth prepared_leaf_default entries q.1).1.2))).
              { move=> h0 h1 hp.
                have [_ [hlegal hlen]] := hready h0 h1 hp.
                have hr := r_compress_record_lookup 0 emptym
                  (shrincs_fxmss_schedule sp) entries q.1 hlen hj.
                have hq : q.1 < shrincs_fxmss_leaf_count sp.1 sp.2
                  by rewrite -(leaf_schedule_length sp hlegal).
                rewrite add0n (leaf_schedule_nth sp q.1 hlegal hq) in hr.
                exact: hr.
              } move=> ht.
              rewrite ht.
              eapply (r_get_rhs_pin (tcr_pp_loc shrincs_thf) (Some pp)).
              { move=> h0 h1 hp.
                have [[_ [_ [hr _]]] _] := hready h0 h1 hp.
                exact: hr.
              } cbn [bind].
              apply r_ret => h0 h1 [[hi _] _].
              by split.
           ++ apply r_ret => h0 h1 [[hi _] _].
              by split.
        -- cbn [code_link].
           apply r_ret => h0 h1 [[hi _] _].
           by split.
Qed.

End Check.
