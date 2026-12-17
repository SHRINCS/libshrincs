(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_collision

    Reject a final digest in the schedule unless the randomizer was
    recorded at this exact coordinate and bound message. As in the EU
    game, only HASH and the final lookup incur a collision charge. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  reprogram fill_avoid fill_exchange heap_observe probability.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params games repro.invariant prf.schedule digest.sampling repro.games digest.games
  digest.filtered digest.invariant bound.digest digest.alignment instance.
From mathcomp Require Import reals distr realsum.
From Shrincs.internal.ssprove.suf Require Import sf_games sf_alignment.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Local Opaque shrincs_fxmss_leaf_capacity scheme.shrincs_fxmss_node
  shrincs_fxmss_lookup_keys.

Lemma sf_digest_forge_bound Q fresh cm sg {T : choiceType}
    (k0 k1 : bool -> raw_code T)
    (ih : forall v h, digest_safe Q h -> forall z,
      `|dfst (Pr_code (k0 v) h) z - dfst (Pr_code (k1 v) h) z|
        <= digest_heap_error Q h)
    h (hsafe : digest_safe Q h) z :
  `|dfst (Pr_code (v ← sf_local_check shrincs_fxmss_sha256 fresh false
      sf_all cm sg ;; k0 v) h) z -
    dfst (Pr_code (v ← sf_local_check shrincs_fxmss_sha256 fresh true
      sf_all cm sg ;; k1 v) h) z|
  <= digest_heap_error Q h.
Proof.
  rewrite !sf_digest_forge_step.
  case hs: (get_heap h shrincs_fxmss_st_loc) => [st|];
    last by rewrite subrr normr0; exact: digest_error_ge0.
  case hd: (get_heap h shrincs_fxmss_done_loc);
    first by rewrite subrr normr0; exact: digest_error_ge0.
  set h1 := set_heap h shrincs_fxmss_done_loc true.
  have [hi hz hc hp] := hsafe.
  have hsafe1 : digest_safe Q h1.
  { apply: (digest_safe_frame Q h) => //; by rewrite /h1 get_set_heap_neq. }
  have he1 : digest_heap_error Q h1 <= digest_heap_error Q h.
  { rewrite /digest_heap_error /h1 get_set_heap_eq !get_set_heap_neq // hs hd /=.
    have hb := digest_forge_charge Q (get_heap h shrincs_fxmss_hcnt_loc) 0 (leq0n _).
    by rewrite mul0r add0r in hb. }
  have hfalse : `|dfst (Pr_code (k0 false) h1) z - dfst (Pr_code (k1 false) h1) z|
      <= digest_heap_error Q h.
  { exact: le_trans (ih false h1 hsafe1 z) he1. }
  case: (shrincs_fxmss_message_valid cm); last exact hfalse.
  case: (shrincs_sf_parse sg) => [[[[a r] i] fsig]|]; last exact hfalse.
  cbn zeta.
  set x := (r, ((st.1.1.1,st.1.2), ((a,i),shrincs_fxmss_bound_message cm))).
  have hcoll md :
    (md \notin codomm (get_heap h shrincs_fxmss_sd_loc) \/ getm (get_heap h
      shrincs_fxmss_rom_loc) x = Some md) ->
    ~~ ((md \in codomm (get_heap h shrincs_fxmss_sd_loc)) &&
      (getm (get_heap h shrincs_fxmss_rt_loc) x.2.2 != Some r)).
  { case=> hm.
    - by rewrite (negbTE hm).
    - exact: digest_filter_safe hi hm. }
  rewrite !digest_lookup_step.
  rewrite /h1 !get_set_heap_neq //.
  case hx: (getm (get_heap h shrincs_fxmss_rom_loc) x) => [md|].
  - rewrite (hcoll md (or_intror hx)).
    exact: le_trans (ih _ h1 hsafe1 z) he1.
  - rewrite !dfst_dlet_commut.
    set hf := fun md => set_heap h1 shrincs_fxmss_rom_loc (setm (get_heap h
      shrincs_fxmss_rom_loc) x md).
    have hf_safe : forall md, md \notin codomm (get_heap h shrincs_fxmss_sd_loc) ->
      digest_safe Q (hf md).
    { move=> md hm.
      apply: (@digest_safe_lookup Q h (hf md) st x md hsafe hs (or_introl hm));
      rewrite /hf /h1;
      repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []];
      reflexivity. }
    have hf_error : forall md, digest_heap_error Q (hf md) = digest_heap_error Q h1.
    { move=> md. rewrite /digest_heap_error /hf /h1.
      repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
      reflexivity. }
    apply: le_trans (digest_sample_split_le (codomm (get_heap h shrincs_fxmss_sd_loc))
      (digest_heap_error Q h1) z _ _ (digest_error_ge0 _ _ _ _) _) _.
    + move=> md hm.
      rewrite (hcoll md (or_introl hm)) -(hf_error md).
      exact: ih _ (hf md) (hf_safe md hm) z.
    + rewrite /digest_heap_error /h1 get_set_heap_eq !get_set_heap_neq // hs hd /=.
      exact: digest_forge_charge hz.
Qed.

Lemma sf_digest_collision_core Q (LA : Locations) (hsep : fseparate LA shrincs_fxmss_locs)
    fresh {T : choiceType} {c : raw_code T} (vc : ValidCode LA I_forge c) :
  forall h, digest_safe Q h -> forall z,
  `|dfst (Pr_code (code_link c (sf_preassigned shrincs_fxmss_sha256 Q fresh false sf_all)) h) z -
    dfst (Pr_code (code_link c (sf_preassigned shrincs_fxmss_sha256 Q fresh true sf_all)) h) z|
  <= digest_heap_error Q h.
Proof.
  induction vc as [a | o x k ho hk ih | lo k hl hk ih |
    lo v k hl hk ih | op k hk ih].
  - move=> h hs z. cbn [code_link].
    rewrite subrr normr0. exact: digest_error_ge0.
  - move=> h hs z. cbn [code_link].
    fmap_invert ho.
    + rewrite !sf_preassigned_gen.
      apply: (@digest_gen_bound Q _ T _ _ _ h hs z).
      by move=> v h' hs' z'; apply: ih.
    + rewrite !sf_preassigned_sign.
      apply: (@digest_sign_bound Q _ T _ _ _ h hs z).
      by move=> v h' hs' z'; apply: ih.
    + rewrite !sf_preassigned_hash.
      apply: (@digest_hash_bound Q _ T _ _ _ h hs z).
      by move=> v h' hs' z'; apply: ih.
    + case: x => cm sg.
      rewrite /sf_preassigned !sf_forgeE.
      apply: (@sf_digest_forge_bound Q fresh _ _ T _ _ _ h hs z).
      by move=> v h' hs' z'; apply: ih.
  - move=> h hs z. cbn [code_link].
    rewrite !Pr_code_get. exact: ih _ h hs z.
  - (* Adversary writes preserve the private state and its error bound. *)
    move=> h hs z. cbn [code_link].
    rewrite !Pr_code_put.
    have hout := notin_has_separate _ _ _ hl hsep.
    have hn (l : Location) (hm : fhas shrincs_fxmss_locs l) : l.1 != lo.1.
    { apply/eqP => he.
      have hin := fhas_in _ _ hm.
      by rewrite -he hin in hout. }
    have hst := hn shrincs_fxmss_st_loc (ltac:(fmap_solve)).
    have hmp := hn shrincs_fxmss_rom_loc (ltac:(fmap_solve)).
    have hrt := hn shrincs_fxmss_rt_loc (ltac:(fmap_solve)).
    have hsd := hn shrincs_fxmss_sd_loc (ltac:(fmap_solve)).
    have hhc := hn shrincs_fxmss_hcnt_loc (ltac:(fmap_solve)).
    have hdone := hn shrincs_fxmss_done_loc (ltac:(fmap_solve)).
    have hs' : digest_safe Q (set_heap h lo v).
    { apply: (digest_safe_frame Q h) => //; by rewrite get_set_heap_neq. }
    have he : digest_heap_error Q (set_heap h lo v) = digest_heap_error Q h.
    { by rewrite /digest_heap_error !get_set_heap_neq. }
    rewrite -he. exact: ih _ hs' z.
  - move=> h hs z. cbn [code_link].
    rewrite !dPr_sample.
    apply: dlet_diff_le; first exact: digest_error_ge0.
    move=> a. exact: ih a h hs z.
Qed.

Lemma sf_digest_filter_sha256_bound Q fresh (A : adversary I_forge) :
  Adv (sf_preassigned shrincs_fxmss_sha256 Q fresh false sf_all)
      (sf_preassigned shrincs_fxmss_sha256 Q fresh true sf_all) A <=
    (shrincs_fxmss_leaf_capacity Q)%:R * ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^
      256)%nat)%:R).
Proof.
  apply: (Adv_nom_ind _ _ _ I_forge
    (fun x : Axioms.R => x <= (shrincs_fxmss_leaf_capacity Q)%:R *
      ((shrincs_fxmss_hash_budget Q + 1)%:R / ((2 ^ 256)%nat)%:R))) => //.
  move=> A' LA' VA' _ sep1 sep2.
  rewrite /AdvantageE.
  have hrun : fhas A_export RUN by fmap_solve.
  have vc := valid_resolve _ _ _ _ RUN tt VA' hrun.
  have hsep : fseparate LA' shrincs_fxmss_locs by exact: sep1.
  rewrite !Pr_Pr_code !resolve_link.
  have hb := sf_digest_collision_core Q LA' hsep fresh vc empty_heap
    (digest_safe_empty Q) true.
  by rewrite /digest_heap_error /digest_error /digest_remaining /= -mulrA in hb.
Qed.
