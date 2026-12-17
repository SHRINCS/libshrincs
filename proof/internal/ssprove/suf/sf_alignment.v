(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)
(** * Shrincs.internal.ssprove.suf.sf_alignment

    Replace lazy signing digests by the eager table of the EU proof.
    The terminal predicate can depend on the complete candidate and log,
    but does not yet inspect unconsumed digest entries. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  reprogram fill_avoid fill_exchange heap_observe probability.
From Shrincs Require Import spec schemes.
From Shrincs.internal.ssprove.fxmss Require Import
  params games repro.invariant prf.schedule digest.sampling repro.games digest.games
  digest.filtered digest.invariant bound.digest digest.alignment instance.
From mathcomp Require Import reals distr realsum.
From Shrincs.internal.ssprove.suf Require Import sf_games.

Import PackageNotation Num.Theory Order.POrderTheory GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Lemma sf_preassigned_gen P Q fresh filter keep setup :
  resolve (sf_preassigned P Q fresh filter keep)
    (mkopsig shrincs_fxmss_op_gen shrincs_fxmss_setup (bytes 48)) setup =
    digest_gen_body P Q setup.
Proof.
  exact: sf_genE.
Qed.

Lemma sf_preassigned_sign P Q fresh filter keep cm :
  resolve (sf_preassigned P Q fresh filter keep)
    (mkopsig shrincs_fxmss_op_sign shrincs_fxmss_message ('option shrincs_fxmss_bytes)) cm =
    digest_sign_body P Q cm.
Proof.
  exact: sf_signE.
Qed.

Lemma sf_preassigned_hash P Q fresh filter keep x :
  resolve (sf_preassigned P Q fresh filter keep)
    (mkopsig shrincs_fxmss_op_hash shrincs_fxmss_hmsg_input ('option (bytes 32))) x =
      digest_hash_body P Q x.
Proof.
  exact: sf_hashE.
Qed.

Local Opaque shrincs_fxmss_lookup.

Lemma sf_digest_forge_step P fresh filter cm sg {T : choiceType}
    (k : bool -> raw_code T) h :
  Pr_code (v ← sf_local_check P fresh filter sf_all cm sg ;; k v) h
    =
  match get_heap h shrincs_fxmss_st_loc with
  | None => dnull
  | Some st =>
      if get_heap h shrincs_fxmss_done_loc then dnull else
      let h1 := set_heap h shrincs_fxmss_done_loc true in
      if shrincs_fxmss_message_valid cm then
        match shrincs_sf_parse sg with
        | None => Pr_code (k false) h1
        | Some (a, r, i, fsig) =>
            let x := (r, ((st.1.1.1, st.1.2),
              ((a, i), shrincs_fxmss_bound_message cm))) in
            Pr_code (md ← shrincs_fxmss_lookup P x ;;
              k (scheme.shrincs_fxmss_verify P st.1.1.1 st.1.2 (a, i) fsig md &&
                fresh (get_heap h shrincs_fxmss_log_loc) cm sg &&
                (if filter then ~~ ((md \in codomm (get_heap h shrincs_fxmss_sd_loc)) &&
                  (getm (get_heap h shrincs_fxmss_rt_loc) x.2.2 != Some r)) else true)
                    && true)) h1
        end
      else Pr_code (k false) h1
  end.
Proof.
  rewrite /sf_local_check /sf_check /sf_all Pr_code_get.
  case: (get_heap h shrincs_fxmss_st_loc) => [st|] /=;
    last by rewrite Pr_code_sample dlet_null_ext.
  rewrite Pr_code_get.
  case: (get_heap h shrincs_fxmss_done_loc) => /=;
    first by rewrite Pr_code_sample dlet_null_ext.
  rewrite Pr_code_put !Pr_code_get.
  rewrite !get_set_heap_neq //.
  case: (shrincs_fxmss_message_valid cm) => //.
  case: (shrincs_sf_parse sg) => [[[[a r] i] fsig]|] //.
  match goal with
  | |- Pr_code (?f ?A ?B ?c ?k0) ?h0 = ?rhs =>
    change (Pr_code (@bind A B c k0) h0 = rhs)
  end.
  by rewrite !bind_assoc.
Qed.

Local Opaque Pr_code shrincs_fxmss_sample_keys shrincs_fxmss_sample_digests
  scheme.shrincs_fxmss_node shrincs_fxmss_lookup_keys.

Lemma sf_digest_align_forge P fresh cm sg {T : choiceType}
    (k0 k1 : bool -> raw_code T)
    (ih : forall v, digest_align_rel P (k0 v) (k1 v)) :
  digest_align_rel P (v ← sf_local_check P fresh false sf_all cm sg ;; k0 v)
    (v ← sf_local_check P fresh false sf_all cm sg ;; k1 v).
Proof.
  move=> h sd js z hi.
  rewrite sf_digest_forge_step.
  case hs: (get_heap h shrincs_fxmss_st_loc) => [st|]; last first.
  { rewrite [dfst dnull]dmarginE dlet_null_ext dnullE.
    symmetry. apply: dlet_at0 => rest.
    rewrite sf_digest_forge_step get_set_heap_neq // hs.
    by rewrite dmarginE dlet_null_ext dnullE. }
  case hd: (get_heap h shrincs_fxmss_done_loc).
  { rewrite [dfst dnull]dmarginE dlet_null_ext dnullE.
    symmetry. apply: dlet_at0 => rest.
    rewrite sf_digest_forge_step.
    repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
    rewrite hs hd. by rewrite dmarginE dlet_null_ext dnullE. }
  set h1 := set_heap h shrincs_fxmss_done_loc true.
  have hi1 : digest_align_inv h1 sd js.
  { apply: (digest_align_frame h) => //; by rewrite /h1 get_set_heap_neq. }
  case hm: (shrincs_fxmss_message_valid cm); last first.
  { rewrite (ih false h1 sd js z hi1).
    apply: eq_dlet_at => rest. rewrite sf_digest_forge_step.
    repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
    rewrite hs hd hm.
    by rewrite /h1 (set_heap_commut _ shrincs_fxmss_sd_loc). }
  case hp: (shrincs_sf_parse sg) => [[[[a r] i] fsig]|]; last first.
  { rewrite (ih false h1 sd js z hi1).
    apply: eq_dlet_at => rest. rewrite sf_digest_forge_step.
    repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
    rewrite hs hd hm hp.
    by rewrite /h1 (set_heap_commut _ shrincs_fxmss_sd_loc). }
  cbn zeta.
  rewrite (digest_align_lookup P _ _ _ (fun md => ih _) h1 sd js z hi1).
  apply: eq_dlet_at => rest. rewrite sf_digest_forge_step.
  repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
  rewrite hs hd hm hp.
  by rewrite /h1 (set_heap_commut _ shrincs_fxmss_sd_loc).
Qed.

Lemma sf_digest_align_core P Q (hl : LosslessCode (shrincs_fxmss_digest_dist P))
    (LA : Locations) (hsep : fseparate LA shrincs_fxmss_locs)
    fresh {T : choiceType} {c : raw_code T} (vc : ValidCode LA I_forge c) :
  digest_align_rel P (code_link c (sf_reprogrammed P Q fresh)) (code_link c
    (sf_preassigned P Q fresh false sf_all)).
Proof.
  induction vc as [a | o x k ho hk ih | lo k hloc hk ih |
    lo v k hloc hk ih | op k hk ih].
  - cbn [code_link]. exact: (digest_align_ret P hl a).
  - cbn [code_link]. fmap_invert ho.
    + rewrite sf_preassigned_gen /sf_reprogrammed sf_genE resolve_lazy_gen.
      apply: (digest_align_gen P Q hl). by move=> v; apply: ih.
    + rewrite sf_preassigned_sign /sf_reprogrammed sf_signE resolve_lazy_sign.
      apply: digest_align_sign. by move=> v; apply: ih.
    + rewrite sf_preassigned_hash /sf_reprogrammed sf_hashE resolve_lazy_hash.
      apply: digest_align_hash. by move=> v; apply: ih.
    + case: x => cm sg.
      rewrite /sf_reprogrammed /sf_preassigned !sf_forgeE.
      apply: sf_digest_align_forge. by move=> v; apply: ih.
  - (* Adversary reads cannot access the private digest table. *)
    cbn [code_link]. apply: digest_align_get; last exact: ih.
    have hout := notin_has_separate _ _ _ hloc hsep.
    apply/eqP => he.
    have hsd : fhas shrincs_fxmss_locs shrincs_fxmss_sd_loc by fmap_solve.
    have hin := fhas_in _ _ hsd.
    by rewrite he hin in hout.
  - (* Adversary writes preserve every private game location. *)
    cbn [code_link].
    have hn (l : Location) (hm : fhas shrincs_fxmss_locs l) : l.1 != lo.1.
    { have hout := notin_has_separate _ _ _ hloc hsep.
      apply/eqP => he. have hin := fhas_in _ _ hm.
      by rewrite -he hin in hout. }
    apply: digest_align_put; try exact: ih;
      apply: hn; fmap_solve.
  - cbn [code_link]. apply: digest_align_sample. exact: ih.
Qed.

Lemma sf_digest_alignment P Q (hl : LosslessCode (shrincs_fxmss_digest_dist P))
    fresh (A : adversary I_forge) :
  Adv (sf_reprogrammed P Q fresh) (sf_preassigned P Q fresh false sf_all) A = 0.
Proof.
  apply: (Adv_nom_ind _ _ _ I_forge (eq^~ (0 : Axioms.R))) => //.
  move=> A' LA' VA' _ sep1 sep2.
  rewrite /AdvantageE.
  have hrun : fhas A_export RUN by fmap_solve.
  have vc := valid_resolve _ _ _ _ RUN tt VA' hrun.
  have hsep : fseparate LA' shrincs_fxmss_locs by exact: sep1.
  rewrite !Pr_Pr_code !resolve_link.
  have he := sf_digest_align_core P Q hl LA' hsep fresh vc empty_heap
    emptym [::] true digest_align_empty.
  rewrite fill_code_nil Pr_fst_ret dlet_unit_ext union0m in he.
  have vc0 : ValidCode (unionm LA' shrincs_fxmss_locs) I_forge (resolve A' RUN tt).
  { apply: valid_injectLocations _ vc. exact: fsubmapUl. }
  have vg : ValidPackage (unionm LA' shrincs_fxmss_locs) [interface] I_forge
    (sf_preassigned P Q fresh false sf_all).
  { apply: valid_package_inject_locations _ (pack_valid (sf_preassigned P Q fresh false sf_all)).
    apply: fsubmapUr. exact: fseparate_compat hsep. }
  have vcl := valid_code_link _ _ _ _ _ _ vc0 vg.
  have hsd : fhas (unionm LA' shrincs_fxmss_locs) shrincs_fxmss_sd_loc.
  { apply: (fsubmap_fhas shrincs_fxmss_locs _ _); last by fmap_solve.
    apply: fsubmapUr. exact: fseparate_compat hsep. }
  have ho := Pr_code_heap_observe _ _ _ vcl _ _ (heap_observe_initial _ _ hsd).
  change (dfst (Pr_code (code_link (resolve A' RUN tt) (sf_preassigned P Q fresh false sf_all))
    (set_heap empty_heap shrincs_fxmss_sd_loc emptym)) =
    dfst (Pr_code (code_link (resolve A' RUN tt) (sf_preassigned P Q fresh false sf_all))
      empty_heap)) in ho.
  rewrite ho in he.
  by rewrite he subrr normr0.
Qed.
