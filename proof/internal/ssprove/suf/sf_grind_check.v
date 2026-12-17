(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_grind_check

    Replace the final option-game test by the strong encoded-input
    check. The recorded counter exists whenever the candidate hits
    the target digits, so an exhausted search cannot trigger SCHECK. *)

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
  leaf.grind.state leaf.grind.reduction leaf.grind.sampling leaf.grind.hop
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared sf_inner sf_reductions sf_grind.
From Shrincs.internal.ssprove.rom Require Import grind_encoding.
From Stdlib Require Import BinInt ZArith.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Import stcrp_option.

Local Opaque Th dBytes r_grind_inv sf_verdict prepared_leaf_forged_ends
  known_message_find r_grind_record r_grind_counters get_heap set_heap
  wots_c_counter_max.

Lemma sf_grind_bit b sp pp a md entry mw :
  (if sf_verdict sf_new_input 0 sp pp a md entry mw && r_grind_hit sp pp a md entry mw
   then b else sf_verdict sf_new_input 0 sp pp a md entry mw) =
  sf_verdict sf_new_input (if b then 0 else 1) sp pp a md entry mw.
Proof.
  case: b; last exact: sf_grind_verdict_ideal.
  by case: sf_verdict; case: r_grind_hit.
Qed.

Lemma sf_grind_check_sim b q :
  ⊢ ⦃ fun '(h0, h1) => r_grind_inv (h0, h1) ⦄
    sf_prepared_check sf_new_input (if b then 0 else 1) q ≈ code_link (sf_grind_check sf_new_input q)
      (fxmss_grind_strong_game (2 ^ 64) b)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ r_grind_inv (h0, h1) ⦄.
Proof.
  rewrite /sf_prepared_check /sf_grind_check.
  cbn [code_link].
  refine (r_get_vs_get_remember_rhs (pre := r_grind_inv) _).
  - move=> [h0 h1] /r_grind_invE [hi _].
    exact: hi prepared_leaf_st_loc (ltac:(rewrite /r_grind_private; fmap_solve)).
  - move=> sto.
    rewrite code_link_assertD.
    ssprove_sync=> hsto.
    case: sto hsto => [st|] hsto; last by [].
    rewrite code_link_assertD.
    ssprove_sync=> hj.
    cbn [code_link].
    refine (r_get_vs_get_remember_rhs
      (pre := r_grind_inv ⋊ rem_rhs prepared_leaf_st_loc (Some st)) _).
    + move=> [h0 h1] [/r_grind_invE [hi _] _].
      exact: hi prepared_leaf_entries_loc (ltac:(rewrite /r_grind_private; fmap_solve)).
    + move=> entries.
      refine (r_get_vs_get_remember_rhs (pre := r_grind_inv ⋊
        rem_rhs prepared_leaf_st_loc (Some st) ⋊ rem_rhs prepared_leaf_entries_loc
          entries) _).
      * move=> [h0 h1] [[/r_grind_invE [hi _] _] _].
        exact: hi prepared_leaf_sd_loc (ltac:(rewrite /r_grind_private; fmap_solve)).
      * move=> sd.
        cbn [code_link].
        case: st hsto hj => pp sp hsto hj.
        have hready h0 h1 :
          (r_grind_inv ⋊ rem_rhs prepared_leaf_st_loc (Some (pp, sp)) ⋊
            rem_rhs prepared_leaf_entries_loc entries ⋊ rem_rhs prepared_leaf_sd_loc sd)
              (h0, h1) ->
          r_grind_block pp true (r_grind_targets sp)
            (r_grind_record 0 emptym sp pp sd (shrincs_fxmss_schedule sp)) (h0, h1) /\
          shrincs_fxmss_structure_legal sp.1 sp.2 /\
          size entries = size (shrincs_fxmss_schedule sp) /\
          r_grind_counters sp pp sd (shrincs_fxmss_schedule sp) entries.
        { move=> [[[/r_grind_invE [hi [he hr]] hs] hc] hd].
          have hs0 := hi prepared_leaf_st_loc (ltac:(rewrite /r_grind_private;
            fmap_solve)).
          have hc0 := hi prepared_leaf_entries_loc (ltac:(rewrite /r_grind_private;
            fmap_solve)).
          have hd0 := hi prepared_leaf_sd_loc (ltac:(rewrite /r_grind_private;
            fmap_solve)).
          change (get_heap h1 prepared_leaf_st_loc = Some (pp, sp)) in hs.
          change (get_heap h1 prepared_leaf_entries_loc = entries) in hc.
          change (get_heap h1 prepared_leaf_sd_loc = sd) in hd.
          rewrite hs0 hs hc0 hc hd0 hd in hr.
          move: hr => [hp [hv [hw [hlen [ht [hcs hlegal]]]]]].
          split; last by repeat split.
          split; first exact: hi.
          split; first exact: hp.
          split; first by rewrite -he.
          by repeat split.
        }
        cbn [fst snd].
        rewrite -sf_grind_bit.
        case htest: (sf_verdict sf_new_input _ _ _ _ _ _ _ && _).
        -- have /andP [hv hhit] := htest.
           have [c hc] : exists c, (nth prepared_leaf_default entries q.1).2 = Some c.
           { move: hhit.
             rewrite /r_grind_hit.
             case he: ((nth prepared_leaf_default entries q.1).2) => [c|] //.
             by exists c.
           }
           eapply (r_fact (known_message_find instance.shrincs_fxmss_sha256 sp pp
             (leaf_coord_at sp
             q.1)
             (leaf_committed_digest sd (leaf_coord_at sp q.1)) = Some c)).
           { move=> h0 h1 hp.
             have [_ [hlegal [_ hcs]]] := hready h0 h1 hp.
             have he := r_grind_counters_nth sp pp sd (shrincs_fxmss_schedule sp)
               entries
               q.1 hcs hj.
             have hq : q.1 < shrincs_fxmss_leaf_count sp.1 sp.2
               by rewrite -(leaf_schedule_length sp hlegal).
             rewrite (leaf_schedule_nth sp q.1 hlegal hq) in he.
             by rewrite -he.
           }
           move=> hfind.
           have he : (nth prepared_leaf_default entries q.1).2 =
             known_message_find instance.shrincs_fxmss_sha256 sp pp (leaf_coord_at sp
               q.1)
               (leaf_committed_digest sd (leaf_coord_at sp q.1)) by rewrite hc hfind.
           have hcollision := sf_grind_collision sp pp (leaf_coord_at sp q.1)
             (leaf_committed_digest sd (leaf_coord_at sp q.1))
             (nth prepared_leaf_default entries q.1) q.2 c he hc hv hhit.
           cbn [code_link].
           rewrite bind_ret sf_grind_resolve.
           eapply (r_get_rhs_pin stcr_option_rev_loc true).
           { move=> h0 h1 hp.
             have [[_ [_ [_ [hr _]]]] _] := hready h0 h1 hp.
             exact: hr.
           }
           cbv beta iota.
           cbn [assertD].
           eapply (r_get_rhs_pin (stcr_option_pp_loc shrincs_thf) (Some pp)).
           { move=> h0 h1 hp.
             have [[_ [_ [hr _]]] _] := hready h0 h1 hp.
             exact: hr.
           }
           cbv beta iota.
           cbn [assertD].
           case: b.
           ++ (* The real game checks the recorded grinding target. *)
              eapply (r_get_rhs_pin (stcr_option_tgts_loc shrincs_thf (bytes 32))
                (r_grind_record 0 emptym sp pp sd (shrincs_fxmss_schedule sp))).
              { move=> h0 h1 hp.
                have [[_ [_ [_ [_ [_ ht]]]]] _] := hready h0 h1 hp.
                exact: ht.
              }
              cbv beta iota.
              eapply (r_fact
                (getm (r_grind_record 0 emptym sp pp sd (shrincs_fxmss_schedule sp)) q.1
                  =
                Some (shrincs_fxmss_grind_tweak (leaf_coord_at sp q.1),
                  (leaf_committed_digest sd (leaf_coord_at sp q.1), c)))).
              { move=> h0 h1 hp.
                have [_ [hlegal _]] := hready h0 h1 hp.
                have hq : q.1 < shrincs_fxmss_leaf_count sp.1 sp.2
                  by rewrite -(leaf_schedule_length sp hlegal).
                have ht := r_grind_record_lookup sp pp sd (shrincs_fxmss_schedule sp) 0
                  emptym q.1 c hj.
                rewrite add0n (leaf_schedule_nth sp q.1 hlegal hq) in ht.
                exact: ht hfind.
              }
              move=> ht.
              rewrite ht.
              rewrite !r_grind_encoded_class andbT.
         cbv beta iota.
         rewrite hcollision.
              apply r_ret => h0 h1 [[[hi _] _] _].
              by split.
           ++ apply r_ret => h0 h1 [[[hi _] _] _].
              by split.
        -- cbn [code_link].
           apply r_ret => h0 h1 [[[hi _] _] _].
           by split.
Qed.
