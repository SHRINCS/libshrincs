(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.split

    For the same canonical forger, strong success partitions exactly into
    public EU-CMA success and a fresh signature on an attempted message.
    The prefix can abort and can adapt its queries to all previous replies.
    Only heaps in its support need to satisfy the log invariant. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude guard.path_rom toolkit.probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.slh Require Import fors.cover_hop.
From Shrincs.internal.ssprove.suf Require Import
  games guard.experiment invariant erasure.
From extructures Require Import fperm.
From mathcomp Require Import reals distr realsum.

Import PackageNotation Shrincs.games.path_rom Shrincs.internal.ssprove.suf.games
  GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

(** The support-restricted form of [shrincs_route_bind_split]. *)
Lemma bind_split_support (T : choice_type) (c : raw_code T)
    (k k0 k1 : T -> raw_code 'bool) h :
  (forall x h', (x,h') \in dinsupp (Pr_code c h) ->
    dfst (Pr_code (k x) h') true =
    dfst (Pr_code (k0 x) h') true + dfst (Pr_code (k1 x) h') true) ->
  dfst (Pr_code (x ← c ;; k x) h) true =
    dfst (Pr_code (x ← c ;; k0 x) h) true +
    dfst (Pr_code (x ← c ;; k1 x) h) true.
Proof.
  move=> hk.
  rewrite !Pr_code_bind !dfst_dlet_commut !dletE.
  rewrite -psumD.
  - by move=> x; rewrite mulr_ge0 // ge0_mu.
  - by move=> x; rewrite mulr_ge0 // ge0_mu.
  - exact: summable_mlet.
  - exact: summable_mlet.
  - apply: eq_psum => -[x s] /=.
    case: (eqVneq (Pr_code c h (x,s)) 0) => [hz|hn].
    + by rewrite hz !mul0r addr0.
    + have hs : (x,s) \in dinsupp (Pr_code c h) by rewrite in_dinsupp.
      by rewrite (hk x s hs) mulrDr.
Qed.

Section Split.
Context (S : path_rom_scheme) (q_s q_h : nat).

Lemma forge_split candidate h : consistent S h ->
  dfst (Pr_code (forge_body S (suf_fresh S) true candidate) h) true =
  dfst (Pr_code (forge_body S (eucma_fresh S) true candidate) h) true +
  dfst (Pr_code (forge_body S (same_fresh S) true candidate) h) true.
Proof.
  move=> hc.
  pose a := get_heap h (ps_log_loc S).
  pose t := get_heap h (returned_loc S).
  have hd := freshness_disjoint S a t candidate.
  rewrite 3!forge_filter (freshness_partition S a t candidate hc).
  move: hd.
  case: (eucma_fresh S a t candidate); case: (same_fresh S a t candidate);
    by rewrite /= ?add0r ?addr0.
Qed.

Lemma prefix_link L (c : raw_code (ps_Msg S × ps_Sig S))
    (vc : ValidCode L (I_EUCMA_prefix S) c) accept :
  code_link c (experiment S accept q_s q_h true) =
  code_link c (SUF_game S q_s q_h true).
Proof.
  apply: code_link_resolve_eq vc _.
  move=> o ho x.
  fmap_invert ho; by simplify_linking.
Qed.

Lemma measure_link L c (vc : ValidCode L (I_EUCMA_prefix S) c) accept :
  code_link (path_rom.measure S c) (experiment S accept q_s q_h true) =
  (candidate ← code_link c (SUF_game S q_s q_h true) ;;
   forge_body S accept true candidate).
Proof.
  rewrite /path_rom.measure code_link_bind (prefix_link L c vc accept).
  congr (bind _ _).
  apply: functional_extensionality => candidate.
  cbn [code_link].
  by rewrite bind_ret resolve_forge.
Qed.

Lemma measure_split L c (vc : ValidCode L (I_EUCMA_prefix S) c)
    (sepL : fseparate L (locations S)) :
  dfst (Pr_code (code_link (path_rom.measure S c)
    (SUF_game S q_s q_h true)) empty_heap) true =
  dfst (Pr_code (code_link (path_rom.measure S c)
    (EUCMA_game S q_s q_h true)) empty_heap) true +
  dfst (Pr_code (code_link (path_rom.measure S c)
    (SAME_game S q_s q_h true)) empty_heap) true.
Proof.
  have vm : ValidCode L (I_EUCMA S) (path_rom.measure S c).
  { have hr : fhas A_export RUN by fmap_solve.
    have hv := valid_resolve _ _ _ _ RUN tt
      (pack_valid (canonical_forger S L c vc)) hr.
    by rewrite ps_forger_run in hv. }
  rewrite (erase_output S q_s q_h true L sepL _ vm).
  rewrite /SUF_game /EUCMA_logged_game /SAME_game 3!(measure_link L c vc).
  apply: bind_split_support => candidate h hs.
  apply: forge_split.
  exact: (consistent_prefix S (suf_fresh S) q_s q_h true L sepL c vc
    empty_heap (consistent_empty S) (candidate,h) hs).
Qed.

Lemma canonical_probability LA c vc (G : game (I_EUCMA S)) (pi : {fperm atom}) :
  disj (pi ∙ (canonical_forger S LA c vc : nom_package)) (G : nom_package) ->
  Pr' (canonical_forger S LA c vc ∘ G)%sep true =
  dfst (Pr_code (code_link (path_rom.measure S (pi ∙ c)) G) empty_heap) true.
Proof.
  move=> hd.
  rewrite -{1}(@rename_alpha _ (canonical_forger S LA c vc : nom_package) pi).
  rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
  by rewrite -rename_resolve ps_forger_run ps_measure_rename.
Qed.

Theorem suf_split LA c (vc : ValidCode LA (I_EUCMA_prefix S) c) :
  let A := canonical_forger S LA c vc in
  AdvOf (SUF_game S q_s q_h) A =
  AdvOf (EUCMA_game S q_s q_h) A + AdvOf (SAME_game S q_s q_h) A.
Proof.
  move=> A.
  pose pi := fresh (locations S, ps_locations S) LA.
  have hd : disj (locations S, ps_locations S) (pi ∙ LA) := fresh_disjoint.
  rewrite /disj supp_prod fdisjointUl in hd.
  case/andP: hd => ht ha.
  have sepL : fseparate (pi ∙ LA : Locations) (locations S).
  { by rewrite fseparate_disj /disj fdisjoint_sym. }
  have hdS : disj (pi ∙ (A : nom_package)) (SUF_game S q_s q_h true : nom_package).
  { rewrite -fseparate_disj; exact: sepL. }
  have hdM : disj (pi ∙ (A : nom_package)) (SAME_game S q_s q_h true : nom_package).
  { exact: hdS. }
  have hdE : disj (pi ∙ (A : nom_package)) (EUCMA_game S q_s q_h true : nom_package).
  { by rewrite disjC /disj. }
  rewrite /A /SUF_game /SAME_game 2!advantage_success ps_advantage_success.
  etransitivity.
  - exact (canonical_probability LA c vc _ pi hdS).
  - etransitivity.
    + exact (measure_split (pi ∙ LA) (pi ∙ c) (mcode_valid (f := pi) vc) sepL).
    + symmetry.
      exact (f_equal2 (fun x y : Axioms.R => x + y)
        (canonical_probability LA c vc _ pi hdE)
        (canonical_probability LA c vc _ pi hdM)).
Qed.

End Split.
