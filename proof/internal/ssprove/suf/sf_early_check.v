(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_early_check

    A dropped opening causes one terminal SMTCR query. Its real answer
    is true by the stored collision witness, and its ideal answer is
    false. With no change in the opening test the answer is local. *)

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

Local Opaque sf_early_inv sf_answer sf_early_gate leaf_win.

Lemma sf_early_inv_ready hash pp sp sd kt h0 h1 :
  ((sf_early_inv hash) ⋊ rem_rhs leaf_opening_st_loc (Some (pp, sp)) ⋊
    rem_rhs leaf_opening_keys_loc kt ⋊ rem_rhs known_message_sd_loc sd) (h0,
      h1) ->
  exists uss,
    [/\ shrincs_fxmss_structure_legal sp.1 sp.2,
      size uss = size (shrincs_fxmss_schedule sp), all (fun us => size us == 32) uss,
      kt = leaf_blocks_keys (shrincs_fxmss_schedule sp) uss &
      r_compress_block pp true (unzip1 (sf_queries hash sp pp
        (shrincs_fxmss_schedule sp) uss))
        (qmap_from 0 (sf_queries hash sp pp (shrincs_fxmss_schedule sp) uss))
          (h0, h1)].
Proof.
  move=> [[[ /sf_early_invE [hi [he hr]] hs] hc] hd].
  have hs0 := hi leaf_opening_st_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
  have hc0 := hi leaf_opening_keys_loc (ltac:(rewrite /r_compress_private;
    fmap_solve)).
  change (get_heap h1 leaf_opening_st_loc = Some (pp, sp)) in hs.
  change (get_heap h1 leaf_opening_keys_loc = kt) in hc.
  rewrite hs0 hs hc0 hc in hr.
  move: hr => [hp [hv [hsp [uss [hlen [huss [hkt [hw ht]]]]]]]].
  exists uss; split=> //.
  split; first exact: hi.
  split; first exact: hp.
  split; first by rewrite -he.
  by repeat split.
Qed.

Lemma sf_table_witness hash sp pp sd kt uss i (mw : bytes 32 * leaf_opening_signature) :
  shrincs_fxmss_structure_legal sp.1 sp.2 ->
  size uss = size (shrincs_fxmss_schedule sp) -> all (fun us => size us == 32) uss ->
  kt = leaf_blocks_keys (shrincs_fxmss_schedule sp) uss ->
  i < size (shrincs_fxmss_schedule sp) ->
  let a := leaf_coord_at sp i in
  let xs := odflt [::] (getm kt a) in
  let md := leaf_committed_digest sd a in
  let v := leaf_win shrincs_fxmss_sha256 sp pp a mw.1 mw.2 xs &&
    sf_early_gate hash true sp pp a xs md mw in
  v && ~~ sf_early_gate hash false sp pp a xs md mw ->
  let ans := sf_answer hash sp pp a xs mw in
  exists t m0,
    [/\ getm (qmap_from 0 (sf_queries hash sp pp (shrincs_fxmss_schedule sp) uss))
          (i * sf_stride hash + ans.1) = Some (t, m0),
      ans.2 != m0 & Th pp t ans.2 = Th pp t m0].
Proof.
  move=> hsp hlen huss -> hi a xs md v /andP[/andP[hw hs] hn] ans.
  have hi' : i < shrincs_fxmss_leaf_count sp.1 sp.2.
  { by rewrite -(leaf_schedule_length sp hsp). }
  have ha := leaf_schedule_nth sp i hsp hi'.
  have hx : xs = nth [::] uss i.
  { rewrite /xs /a.
    have hk := leaf_values_keys_nth _ _ _ (leaf_schedule_uniq sp hsp) hlen hi.
    by rewrite ha in hk; rewrite hk. }
  have hsize : size xs = 32.
  { rewrite hx; apply/eqP; apply: (allP huss).
    by apply: mem_nth; rewrite hlen. }
  have [t [m0 [hq hne hc]]] := sf_early_witness hash sp pp a xs md mw hsize hw hs hn.
  exists t, m0; split => //.
  have hm := qmap_from_get 0 (sf_queries hash sp pp (shrincs_fxmss_schedule sp) uss)
    (i * sf_stride hash + ans.1).
  rewrite add0n in hm; rewrite hm.
  apply: (sf_query_lookup hash sp pp _ uss i ans.1 _ hlen huss hi).
  by rewrite ha -hx.
Qed.

Lemma sf_early_check_bit hash b sp pp a xs md mw w :
  let real := w && sf_early_gate hash true sp pp a xs md mw in
  w && sf_early_gate hash b sp pp a xs md mw =
    if real && ~~ sf_early_gate hash false sp pp a xs md mw then b else real.
Proof.
  have := sf_early_weaker hash sp pp a xs md mw.
  case: b; case: w; case: (sf_early_gate hash false sp pp a xs md mw);
    case: (sf_early_gate hash true sp pp a xs md mw) => //= h; by have := h isT.
Qed.

Lemma sf_early_check_sim hash b q :
  ⊢ ⦃ fun '(h0, h1) => (sf_early_inv hash) (h0, h1) ⦄
    sf_known_check (sf_early_gate hash b) q ≈ code_link (sf_early_check hash q)
      (SMTCR_game shrincs_thf (sf_class hash) (sf_budget hash) b)
  ⦃ fun '(x0, h0) '(x1, h1) => x0 = x1 /\ (sf_early_inv hash) (h0, h1) ⦄.
Proof.
  rewrite /sf_known_check /sf_early_check.
  cbn [code_link].
  refine (r_get_vs_get_remember_rhs (pre := (sf_early_inv hash)) _).
  - move=> [h0 h1] /sf_early_invE [hi _].
    exact: hi leaf_opening_st_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
  - move=> sto.
    rewrite code_link_assertD.
    ssprove_sync => hsto.
    case: sto hsto => [st|] //= hsto.
    rewrite code_link_assertD.
    ssprove_sync => hj.
    cbn [code_link].
    refine (r_get_vs_get_remember_rhs
      (pre := (sf_early_inv hash) ⋊ rem_rhs leaf_opening_st_loc (Some st)) _).
    + move=> [h0 h1] [/sf_early_invE [hi _] _].
      exact: hi leaf_opening_keys_loc (ltac:(rewrite /r_compress_private;
        fmap_solve)).
    + move=> kt.
      refine (r_get_vs_get_remember_rhs
        (pre := (sf_early_inv hash) ⋊ rem_rhs leaf_opening_st_loc (Some st) ⋊
          rem_rhs leaf_opening_keys_loc kt) _).
      * move=> [h0 h1] [[/sf_early_invE [hi _] _] _].
        exact: hi known_message_sd_loc (ltac:(rewrite /r_compress_private; fmap_solve)).
      * move=> sd.
        cbn [code_link].
        case: st hsto hj => pp sp hsto hj.
        cbn [fst snd].
        set a := leaf_coord_at sp q.1.
        set md := leaf_committed_digest sd a.
        set xs := odflt [::] (getm kt a).
        rewrite sf_early_check_bit.
        set v := leaf_win _ _ _ _ _ _ _ && _.
        case hv: (v && ~~ sf_early_gate hash false sp pp a xs md q.2).
        -- set ans := sf_answer hash sp pp a xs q.2.
           cbn [code_link].
           rewrite bind_ret r_compress_resolve_check_class.
           eapply (r_get_rhs_pin tcr_rev_loc true).
           { move=> h0 h1 hp.
             have [uss [_ _ _ _ [_ [_ [_ [hr _]]]]]] :=
               sf_early_inv_ready hash pp sp sd kt h0 h1 hp.
             exact: hr. }
           cbv beta iota.
           cbn [assertD].
           case: b; cbn [andb].
           ++ eapply r_get_remember_rhs => tg.
              eapply (r_fact (exists t m0,
                [/\ getm tg (q.1 * sf_stride hash + ans.1) = Some (t, m0),
                  ans.2 != m0 & Th pp t ans.2 = Th pp t m0])).
              { move=> h0 h1 [hp htg].
                have [uss [hsp hlen huss he hb]] :=
                  sf_early_inv_ready hash pp sp sd kt h0 h1 hp.
                have [_ [_ [_ [_ [_ hmap]]]]] := hb.
                change (get_heap h1 (tcr_tgts_loc shrincs_thf) = tg) in htg.
                rewrite -htg hmap.
                exact: (sf_table_witness hash sp pp sd kt uss q.1 q.2 hsp hlen huss he hj hv). }
              move=> [t [m0 [ht hne hcol]]].
              rewrite ht.
              eapply (r_get_rhs_pin (tcr_pp_loc shrincs_thf) (Some pp)).
              { move=> h0 h1 [hp htg].
                have [uss [_ _ _ _ [_ [_ [hr _]]]]] :=
                  sf_early_inv_ready hash pp sp sd kt h0 h1 hp.
                exact: hr. }
              cbn [bind].
              rewrite hne hcol eqxx.
              apply r_ret => h0 h1 [[[[hi _] _] _] _].
              by split.
           ++ apply r_ret => h0 h1 [[[hi _] _] _].
              by split.
        -- cbn [code_link].
           apply r_ret => h0 h1 [[[hi _] _] _].
           by split.
Qed.
