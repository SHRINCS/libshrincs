(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.erasure

    With EU-CMA freshness, forgetting the returned signatures recovers
    the public experiment. This holds for arbitrary adaptive interactions
    and both bits, including aborting executions. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude games.defer toolkit.probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import heap_erasure grind_transport.
From Shrincs.internal.ssprove.suf Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation Shrincs.games.path_rom Shrincs.internal.ssprove.suf.games.
#[local] Open Scope package_scope.

Section Erasure.
Context (S : path_rom_scheme) (q_s q_h : nat) (bit : bool).

Definition ghost_ids := [:: (returned_loc S).1].
Definition erase := erase_heap ghost_ids.

Lemma erase_original o x h : fhas (I_EUCMA S) o ->
  Pr_code (resolve (EUCMA_game S q_s q_h bit) o x) (erase h) =
  dmargin (tw_pair erase) (Pr_code (resolve (EUCMA_game S q_s q_h bit) o x) h).
Proof.
  move=> ho.
  apply: completed_transport_pr.
  apply: (erase_heap_frame ghost_ids (ps_locations S)).
  - by move=> l hl; fmap_invert hl.
  - exact: valid_resolve _ _ _ _ _ _ (pack_valid (EUCMA_game S q_s q_h bit)) ho.
Qed.

Lemma erase_sign q h :
  dmargin (tw_pair erase) (Pr_code (path_rom.sign_body S q_s q) h) =
  dmargin (tw_pair erase) (Pr_code (sign_with_log S q_s q) h).
Proof.
  rewrite /sign_with_log -{1}(bind_ret _ (path_rom.sign_body S q_s q)).
  rewrite !Pr_code_bind !dmargin_dlet_ext.
  apply: eq_dlet => -[[sig|] s].
  - (* Erase the one write that records a successful reply. *)
    rewrite /record_return Pr_code_get Pr_code_put !Pr_code_ret.
    by rewrite !dmarginE !dlet_unit_ext /tw_pair /= /erase erase_heap_hidden.
  - by [].
Qed.

Lemma erase_forge candidate h :
  Pr_code (path_rom.forge_body S bit candidate) h =
  Pr_code (forge_body S (eucma_fresh S) bit candidate) h.
Proof.
  have he : Pr_code (path_rom.check_body S candidate) h =
      Pr_code (check_body S (eucma_fresh S) candidate) h.
  { rewrite /path_rom.check_body /check_body !Pr_code_get.
    case: (get_heap h (ps_st_loc S)) => [st|] //.
    rewrite !Pr_code_get.
    by case: (get_heap h ps_done_loc). }
  by rewrite /path_rom.forge_body /forge_body !Pr_code_bind he.
Qed.

Lemma erase_oracle o x h : fhas (I_EUCMA S) o ->
  Pr_code (resolve (EUCMA_game S q_s q_h bit) o x) (erase h) =
  dmargin (tw_pair erase)
    (Pr_code (resolve (EUCMA_logged_game S q_s q_h bit) o x) h).
Proof.
  move=> ho.
  rewrite (erase_original o x h ho).
  fmap_invert ho.
  - (* GEN *)
    by simplify_linking.
  - (* SIGN *)
    rewrite /EUCMA_game /EUCMA_logged_game /experiment /resolve /= !coerce_kleisliE.
    exact: erase_sign.
  - (* HASH *)
    by simplify_linking.
  - (* FORGE *)
    rewrite /EUCMA_game /EUCMA_logged_game /experiment /resolve /= !coerce_kleisliE.
    by rewrite erase_forge.
Qed.

Lemma erase_adaptive L (sepL : fseparate L (locations S))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_EUCMA S) c) h :
  Pr_code (code_link c (EUCMA_game S q_s q_h bit)) (erase h) =
  dmargin (tw_pair erase)
    (Pr_code (code_link c (EUCMA_logged_game S q_s q_h bit)) h).
Proof.
  have hn l : fhas L l -> l.1 \notin ghost_ids.
  { move=> hl.
    have hs := notin_has_separate _ _ _ hl sepL.
    move: hs; rewrite /locations domm_union in_fsetU negb_or => /andP [_ hs].
    by move: hs; rewrite domm_mkfmap /ghost_ids !inE. }
  eapply pr_transport_link with (P := fun _ => True) (L := L) (I := I_EUCMA S).
  - move=> s l hl; exact: erase_heap_get (hn l hl).
  - move=> s l v hl; exact: erase_heap_put (hn l hl).
  - by [].
  - move=> o x ho s _; exact: erase_oracle.
  - by move=> o x ho s _ out hout.
  - exact: vc.
  - by [].
Qed.

Lemma erase_output L (sepL : fseparate L (locations S))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_EUCMA S) c) :
  dfst (Pr_code (code_link c (EUCMA_game S q_s q_h bit)) empty_heap) =
  dfst (Pr_code (code_link c (EUCMA_logged_game S q_s q_h bit)) empty_heap).
Proof.
  have he := erase_adaptive L sepL c vc empty_heap.
  rewrite /erase erase_heap_empty in he.
  by rewrite he dmarginE dlet_dmargin_ext [in RHS]dmarginE.
Qed.

End Erasure.
