(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_outer_check

    At an anchored leaf the full payload test agrees with checking the
    WOTS+C opening in the known-message service. A failed search leaves
    no successful opening to exclude. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params shape games instance tree.nodes leaf.opening leaf.commitments
  leaf.known_message_game leaf.paths leaf.context leaf.outer_state leaf.known_message
  scheme tree.forgery tree.classify paired.reduction digest.filtered
  leaf.outer_forge leaf.outer_sign leaf.outer_hop.
From Shrincs.internal.ssprove.lib.math Require Import merkle.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_history sf_anchor sf_known.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_anchored : sf_filter :=
  fun st kt sd a md sg =>
    keep_paired_free shrincs_fxmss_sha256 st kt a md sg &&
    sf_distinct shrincs_fxmss_sha256 st kt sd a md sg.

Local Opaque shrincs_fxmss_sha256 leaf_outer_inv leaf_outer_rel.

Lemma sf_outer_check st kt sd rt lg roots q result :
  q.1 < size (shrincs_fxmss_schedule st.2) ->
  (leaf_win shrincs_fxmss_sha256 st.2 st.1.1.1 (leaf_coord_at st.2 q.1) q.2.1 q.2.2
    (odflt [::] (getm kt (leaf_coord_at st.2 q.1))) &&
    sf_strong_gate st.2 st.1.1.1 (leaf_coord_at st.2 q.1)
      (odflt [::] (getm kt (leaf_coord_at st.2 q.1)))
      (leaf_committed_digest sd (leaf_coord_at st.2 q.1)) q.2) = result ->
  ⊢ ⦃ λ '(h0,h1), leaf_outer_forge_pre st kt sd rt lg roots (h0,h1) ⦄
    ret result ≈ sf_known_check sf_strong_gate q
  ⦃ λ '(x,h0) '(y,h1), x = y /\ leaf_outer_inv (h0,h1) ⦄.
Proof.
  move=> hq hw.
  rewrite /sf_known_check.
  eapply (r_get_rhs_pin leaf_opening_st_loc (Some (st.1.1.1,st.2))).
  { move=> h0 h1 hp; by have [hs _ _] := leaf_outer_forge_service st kt sd rt lg roots h0 h1 hp. }
  cbn [bind assertD getSome].
  rewrite hq; cbn [bind assertD].
  eapply (r_get_rhs_pin leaf_opening_keys_loc kt).
  { move=> h0 h1 hp; by have [_ hk _] := leaf_outer_forge_service st kt sd rt lg roots h0 h1 hp. }
  eapply (r_get_rhs_pin known_message_sd_loc sd).
  { move=> h0 h1 hp; by have [_ _ hd] := leaf_outer_forge_service st kt sd rt lg roots h0 h1 hp. }
  rewrite hw.
  apply: r_ret=> h0 h1 /leaf_outer_forge_preE[hi _]; by split.
Qed.

Local Opaque leaf_ctx_case shrincs_fxmss_verify shrincs_fxmss_full_case
  keep_paired_free sf_known_check.

Definition sf_outer_left (fresh : sf_freshness) (st : shrincs_fxmss_state) kt (sd :
  shrincs_fxmss_digest_table) rt (lg : seq shrincs_fxmss_message) cm sg (r : bytes 16) a md
  fsig : raw_code 'bool :=
  ret (shrincs_fxmss_verify shrincs_fxmss_sha256 st.1.1.1 st.1.2 a fsig md &&
    fresh lg cm sg && ~~ ((md \in codomm sd) &&
    (getm rt (a, shrincs_fxmss_bound_message cm) != Some r)) &&
    sf_anchored st kt sd a md fsig).

Definition sf_outer_right (fresh : sf_freshness) (st : shrincs_fxmss_state) roots (sd :
  shrincs_fxmss_digest_table) rt (lg : seq shrincs_fxmss_message) cm sg (r : bytes 16) a md
  fsig : raw_code 'bool :=
  if shrincs_fxmss_verify shrincs_fxmss_sha256 st.1.1.1 st.1.2 a fsig md &&
    fresh lg cm sg && ~~ ((md \in codomm sd) &&
    (getm rt (a, shrincs_fxmss_bound_message cm) != Some r)) then
    match leaf_ctx_case st roots a md fsig with
    | Some FAnchor => sf_known_check sf_strong_gate
        (leaf_slot st.2 a, (md, slice fsig 0 (2 + WOTS_C_CHAINS_SIZE)))
    | _ => ret false
    end
  else ret false.

Lemma sf_outer_tail fresh st kt sd rt lg roots cm sg r a md fsig :
  shrincs_fxmss_message_valid cm ->
  ⊢ ⦃ λ '(h0,h1), leaf_outer_forge_pre st kt sd rt lg roots (h0,h1) ⦄
    sf_outer_left fresh st kt sd rt lg cm sg r a md fsig
    ≈ sf_outer_right fresh st roots sd rt lg cm sg r a md fsig
  ⦃ λ '(x,h0) '(y,h1), x = y /\ leaf_outer_inv (h0,h1) ⦄.
Proof.
  move=> hm.
  apply rpre_hypothesis_rule=> u0 u1 hp.
  have [hsp hroot hsd hlog hroots] := leaf_outer_forge_facts st kt sd rt lg roots u0 u1 hp.
  eapply rpre_weaken_rule with
    (pre := fun '(h0,h1) => leaf_outer_forge_pre st kt sd rt lg roots (h0,h1)); last first.
  - by move=> h0 h1 /= [-> ->].
  - rewrite /sf_outer_left /sf_outer_right /sf_anchored hroots
      (leaf_ctx_case_honest st kt a md fsig hsp).
    case hg: (shrincs_fxmss_verify shrincs_fxmss_sha256 st.1.1.1 st.1.2 a fsig md &&
      fresh lg cm sg && ~~ ((md \in codomm sd) &&
      (getm rt (a,shrincs_fxmss_bound_message cm) != Some r))); last first.
    + cbn [andb]; apply: r_ret=> h0 h1 /leaf_outer_forge_preE[hi _]; by split.
    + have /andP [/andP [hv _] _] := hg.
      rewrite (leaf_outer_keep shrincs_fxmss_sha256 st kt a md fsig hsp hroot hv).
      case hc: (shrincs_fxmss_full_case shrincs_fxmss_sha256 st kt a md fsig)
        => [[p x y|p xy node|p node|]|];
        cbn [andb]; try (by apply: r_ret=> h0 h1 /leaf_outer_forge_preE[hi _]; split).
      have [ha hw] := leaf_outer_anchor shrincs_fxmss_sha256 st kt a md fsig
        hsp hroot hv hc.
      have [hj he] := leaf_schedule_slot st.2 a hsp ha.
      apply: sf_outer_check.
      * by rewrite (leaf_schedule_length st.2 hsp).
      * rewrite he hw andTb.
        have hs : isSome (getm sd a) := allP hsd a ha.
        rewrite /sf_distinct /sf_strong_gate /leaf_committed_digest.
        cbn [fst snd].
        case hd: (getm sd a) => [d|] in hs *; last by [].
        cbn [odflt].
        case: (eqVneq md d) => [ed|hne].
      -- subst d. by rewrite !eqxx (sf_anchor_payload st kt a md fsig hsp hroot hv hc).
      -- have hn : (Some d == Some md) = false.
         { apply/eqP => -[hdm]. by rewrite hdm eqxx in hne. }
         by rewrite hn.
Qed.
