(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_ud_check

    Both endpoint couplings pass the very same counter and candidate
    to the test. The final coupling uses the counter stored alongside
    the prepared chains, including the no-counter case. *)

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
  leaf.fixed_batch leaf.batch leaf.uniform leaf.prepare leaf.coupling_sampling leaf.prepared
  leaf.initial_coupling leaf.prepared_coupling
  leaf.compress.reduction leaf.compress.pure leaf.compress.sampling
  leaf.compress.hop leaf.chain_tcr.reduction leaf.chain_tcr.sampling leaf.chain_tcr.hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known
  sf_input sf_prepared.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

#[local] Arguments known_message_gen_body : simpl never.
#[local] Arguments known_message_sign_body : simpl never.

Lemma sf_initial_genE gate sp sd :
  resolve (sf_known gate)
    (known_message_gen, (shrincs_fxmss_structure × shrincs_fxmss_digest_table,
      leaf_opening_public)) (sp, sd) =
    known_message_gen_body shrincs_fxmss_sha256 sp sd.
Proof. by rewrite /sf_known /resolve /= coerce_kleisliE. Qed.

Lemma sf_initial_signE gate j :
  resolve (sf_known gate)
    (known_message_sign, ('nat, 'option leaf_opening_signature)) j =
    known_message_sign_body j.
Proof. by rewrite /sf_known /resolve /= coerce_kleisliE. Qed.

Lemma sf_initial_evalE gate q :
  resolve (sf_known gate)
    (known_message_eval, (leaf_opening_eval_input, bytes 16)) q =
    (pp ← leaf_opening_seed shrincs_fxmss_sha256 ;;
     ret (shrincs_fxmss_hash_eval shrincs_fxmss_sha256 pp q.1 q.2)).
Proof. by rewrite /sf_known /resolve /= coerce_kleisliE. Qed.

Local Opaque Th dBytes known_message_coupling_inv prepared_leaf_coupling_inv
  sf_verdict known_message_find get_heap set_heap wots_c_counter_max.

Lemma sf_final_verdict gate sp pp a md entry mw :
  entry.2 = known_message_find shrincs_fxmss_sha256 sp pp a md ->
  sf_verdict gate 0 sp pp a md entry mw =
    (leaf_recover shrincs_fxmss_sha256 sp pp a mw.1 mw.2 ==
      Some (Th pp (shrincs_fxmss_pk_tweak a)
        (r_compress_encode
          entry.1.2))) &&
    gate (known_message_find shrincs_fxmss_sha256 sp pp a md) md mw.
Proof.
  move=> he.
  rewrite (sf_verdict_before_chain gate 0 sp pp a md entry mw isT).
  cbv zeta.
  rewrite /leaf_recover
    Shrincs.internal.ssprove.fxmss.scheme.shrincs_fxmss_leaf_recover_verify he.
  have h02 : 0 < 2 by [].
  by rewrite eqxx h02 !andbT.
Qed.

Local Opaque leaf_recover.

Lemma sf_initial_check gate q :
  ⊢ ⦃ fun '(h0, h1) => known_message_coupling_inv (h0, h1) ⦄
    sf_known_check (sf_leaf_input gate) q ≈ sf_ud_check gate q
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ known_message_coupling_inv (h0, h1) ⦄.
Proof.
  rewrite /sf_known_check /sf_ud_check.
  sync_eq st0 st1.
  { move=> h0 h1 [[/known_message_coupling_invE [_ [_ [he _]]] hs0] hs1].
    by rewrite /rem_inv /= in hs0 hs1; rewrite hs0 hs1 in he.
  }
  move=> he; subst st1.
  ssprove_sync=> hs.
  case: st0 hs => [[pp sp]|] //= hs.
  ssprove_sync=> hj.
  eapply r_get_remember_lhs => entries.
  eapply r_get_remember_rhs => roots.
  sync_eq sd0 sd1.
  { move=> h0 h1 [[[[[[/known_message_coupling_invE [_ [_ [_ [he _]]]] _] _] _] _] hd0]
    hd1].
    by rewrite /rem_inv /= in hd0 hd1; rewrite hd0 hd1 in he.
  }
  move=> he; subst sd1.
  apply r_ret.
  move=> h0 h1 [[[[[[hi hs0] hs1] he] hr] hd0] hd1].
  split; last exact: hi.
  move: hi => /known_message_coupling_invE [_ [_ [_ [_ [_ hrel]]]]].
  change (get_heap h0 leaf_opening_st_loc = Some (pp, sp)) in hs0.
  rewrite hs0 in hrel.
  move: hrel => [hp [hsp [hroots hcache]]].
  change (get_heap h0 leaf_opening_keys_loc = entries) in he.
  change (get_heap h1 leaf_ctx_ud_roots = roots) in hr.
  change (get_heap h0 known_message_sd_loc = sd0) in hd0.
  rewrite he in hroots.
  rewrite hr in hroots.
  rewrite hroots leaf_opening_rootsE.
  rewrite (nth_map (uint U8 0, uint U64 0)); first exact: hj.
  rewrite (leaf_schedule_nth sp q.1 hsp); first by
    rewrite -(leaf_schedule_length sp hsp).
  by rewrite leaf_winE /sf_leaf_input.
Qed.

Lemma sf_final_check gate q :
  ⊢ ⦃ fun '(h0, h1) => prepared_leaf_coupling_inv (h0, h1) ⦄
    sf_prepared_check gate 0 q ≈ sf_ud_check gate q
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ prepared_leaf_coupling_inv (h0, h1) ⦄.
Proof.
  rewrite /sf_prepared_check /sf_ud_check.
  sync_eq st0 st1.
  { move=> h0 h1 [[/prepared_leaf_coupling_invE [_ [_ [he _]]] hs0] hs1].
    by rewrite /rem_inv /= in hs0 hs1; rewrite hs0 hs1 in he.
  }
  move=> he; subst st1.
  ssprove_sync=> hs.
  case: st0 hs => [[pp sp]|] //= hs.
  ssprove_sync=> hj.
  eapply r_get_remember_lhs => entries.
  eapply r_get_remember_rhs => roots.
  sync_eq sd0 sd1.
  { move=> h0 h1 [[[[[[/prepared_leaf_coupling_invE [_ [_ [_ [he _]]]] _] _] _] _] hd0]
    hd1].
    by rewrite /rem_inv /= in hd0 hd1; rewrite hd0 hd1 in he.
  }
  move=> he; subst sd1.
  apply r_ret.
  move=> h0 h1 [[[[[[hi hs0] hs1] he] hr] hd0] hd1].
  split; last exact: hi.
  move: hi => /prepared_leaf_coupling_invE [_ [_ [_ [_ [_ hrel]]]]].
  change (get_heap h0 prepared_leaf_st_loc = Some (pp, sp)) in hs0.
  rewrite hs0 in hrel.
  move: hrel => [hp [hsp [hlen [hroots [hcache hcs]]]]].
  change (get_heap h0 prepared_leaf_entries_loc = entries) in he.
  change (get_heap h1 leaf_ctx_ud_roots = roots) in hr.
  change (get_heap h0 prepared_leaf_sd_loc = sd0) in hd0.
  rewrite he in hlen hroots hcs.
  rewrite hr in hroots.
  rewrite hd0 in hcs.
  rewrite hroots (prepared_leaf_coupling_roots_nth _ _ _ _ hsp hlen hj).
  apply: sf_final_verdict.
  exact: hcs _ hj.
Qed.
