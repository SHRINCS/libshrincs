(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_provenance

    Eliminate exact returns at the filtered endpoint. The canonical
    adversary reaches the final call through one common prefix, whose
    support satisfies the return invariant even after adaptive queries. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability games.canonical
  toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games scheme instance
  shape bridge.model bridge.adapter leaf.paths digest.games digest.sampling.
From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.fxmss Require Import digest.filtered repro.games.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment prf.message
  router.split router.stateful.
From Shrincs.internal.ssprove.suf Require Import games prf_games prf_lift sf_games
  sf_router sf_alignment sf_history sf_preserve sf_wire sf_prefix sf_bytes.
From Shrincs.internal.ssprove.lib Require Import guard.path_rom.
From Shrincs.internal.ssprove.slh Require Import fors.cover_hop.
From extructures Require Import fperm.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope nat_scope.
#[local] Open Scope sep_scope.

Section Coupling.
Context (P : shrincs_fxmss_params) (Q : shrincs_fxmss_resources)
  (hedged : bool) (q_s q_h : nat).
Let accept := same_fresh (shrincs_rom_scheme hedged).
Let R := shrincs_R_logged_stateful accept hedged q_s q_h.
Let G keep := sf_preassigned P Q sf_forwarded true keep.
Let H keep := sf_linked P Q accept hedged q_s q_h keep.

Lemma sf_measure_link L c
    (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c) keep :
  code_link (path_rom.measure (shrincs_rom_scheme hedged) c) (H keep) =
    (candidate ← code_link c (H sf_all) ;;
     code_link (sf_router_forge accept candidate) (G keep)).
Proof.
  have he : code_link c (H keep) = code_link c (H sf_all).
  { apply: code_link_resolve_eq vc _.
    move=> o ho x.
    rewrite /H /sf_linked !resolve_link.
    fmap_invert ho.
    - by rewrite sf_router_genE /sf_preassigned
        !(sf_service_prefix _ _ _ _ _ _ _ (sf_gen_prefix x)).
    - by rewrite sf_router_signE /sf_router_sign !shrincs_logged_sign_link
        /sf_preassigned !(sf_service_prefix _ _ _ _ _ _ _ (sf_sign_prefix hedged q_s x)).
    - by rewrite sf_router_hashE /sf_preassigned
        !(sf_service_prefix _ _ _ _ _ _ _ (sf_hash_prefix q_h x)). }
  rewrite /path_rom.measure code_link_bind he.
  congr (bind _ _).
  apply: functional_extensionality => candidate.
  cbn [code_link].
  by rewrite bind_ret /H /sf_linked resolve_link sf_router_forgeE.
Qed.

Lemma sf_measure_distinct L c
    (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c)
    (hs : fseparate L sf_private) :
  Pr_code (code_link (path_rom.measure (shrincs_rom_scheme hedged) c)
    (H sf_all)) empty_heap =
  Pr_code (code_link (path_rom.measure (shrincs_rom_scheme hedged) c)
    (H (sf_distinct P))) empty_heap.
Proof.
  rewrite !(sf_measure_link L c vc) !Pr_code_bind.
  apply: distr_ext => z.
  apply: eq_in_dlet => // -[candidate h] ho z'.
  have hi := sf_prefix_history P Q accept hedged q_s q_h L hs c vc empty_heap
    (sf_history_empty P) (candidate,h) ho.
  cbn [fst snd] in hi |- *.
  by rewrite /G /accept (sf_forge_distinct P Q hedged h candidate hi).
Qed.

Lemma sf_linked_probability LA c vc keep (pi : {fperm atom}) :
  disj (pi ∙ (shrincs_forger hedged LA c vc : nom_package)) (H keep) ->
  Pr' ((shrincs_forger hedged LA c vc ∘ R) ∘ G keep) true =
  dfst (Pr_code (code_link (path_rom.measure (shrincs_rom_scheme hedged) (pi ∙ c))
    (H keep)) empty_heap) true.
Proof.
  move=> hd.
  have hr : disj (R : nom_package) (G keep : nom_package) by ssprove_separate_solve.
  rewrite -sep_link_assoc -(share_link_sep_link hr).
  rewrite -{1}(@rename_alpha _ (shrincs_forger hedged LA c vc : nom_package) pi).
  rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
  by rewrite -rename_resolve /shrincs_forger ps_forger_run ps_measure_rename.
Qed.

Theorem sf_byte_provenance LA c vc :
  let A := shrincs_forger hedged LA c vc in
  Pr' ((A ∘ R) ∘ G sf_all) true = Pr' ((A ∘ R) ∘ G (sf_distinct P)) true.
Proof.
  cbv zeta.
  pose A := shrincs_forger hedged LA c vc.
  pose pi := fresh (H sf_all) (A : nom_package).
  have hd : disj (pi ∙ (A : nom_package)) (H sf_all).
  { rewrite disjC. exact: fresh_disjoint. }
  have hs : fseparate (pi ∙ LA : Locations) sf_private.
  { rewrite -fseparate_disj in hd. exact: hd. }
  rewrite (sf_linked_probability LA c vc sf_all pi hd)
    (sf_linked_probability LA c vc (sf_distinct P) pi hd).
  by rewrite (sf_measure_distinct (pi ∙ LA) (pi ∙ c) (mcode_valid (f := pi) vc) hs).
Qed.

End Coupling.
