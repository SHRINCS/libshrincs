(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.prf_route

    Partition canonical post-PRF success by the first byte of the
    candidate signature. The two real games share the entire logged
    prefix. As in the EU split, a malformed signature stays on the
    stateful side unless its indicator selects the stateless path.
    Verification, including aborts and any final lookup, precedes the
    route filter. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.path_rom.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment router.split.
From Shrincs.internal.ssprove.slh Require Import fors.cover_hop.
From Shrincs.internal.ssprove.suf Require Import prf_games split.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma shrincs_logged_measure accept hedged q_s q_h route L c
    (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c) :
  code_link (path_rom.measure (shrincs_rom_scheme hedged) c)
    (shrincs_logged_post_prf accept hedged q_s q_h route true) =
  (candidate ← code_link c (shrincs_logged_post_prf accept hedged q_s q_h None true) ;;
   shrincs_logged_forge accept route true candidate).
Proof.
  have he : code_link c (shrincs_logged_post_prf accept hedged q_s q_h route true) =
      code_link c (shrincs_logged_post_prf accept hedged q_s q_h None true).
  { apply: code_link_resolve_eq vc _.
    move=> o ho x.
    rewrite /shrincs_logged_post_prf.
    fmap_invert ho.
    - by rewrite !shrincs_logged_genE.
    - by rewrite !shrincs_logged_signE.
    - by rewrite !shrincs_logged_hashE. }
  rewrite /path_rom.measure code_link_bind he.
  congr (bind _ _).
  apply: functional_extensionality => candidate.
  cbn [code_link].
  by rewrite bind_ret /shrincs_logged_post_prf shrincs_logged_forgeE.
Qed.

Lemma shrincs_logged_measure_split accept hedged q_s q_h L c
    (vc : ValidCode L (path_rom.I_EUCMA_prefix (shrincs_rom_scheme hedged)) c) h :
  let prob := fun route => dfst (Pr_code
    (code_link (path_rom.measure (shrincs_rom_scheme hedged) c)
      (shrincs_logged_post_prf accept hedged q_s q_h route true)) h) true in
  prob None = prob (Some false) + prob (Some true).
Proof.
  cbv beta zeta.
  rewrite 3!(shrincs_logged_measure _ _ _ _ _ L c vc).
  apply: shrincs_route_bind_split => candidate h'.
  rewrite /shrincs_logged_forge.
  change (fun verdict : bool => (ret (true && verdict) : raw_code 'bool)) with
    (fun verdict : bool => (ret verdict : raw_code 'bool)).
  rewrite bind_ret.
  exact: shrincs_route_verdict_split.
Qed.

Lemma shrincs_logged_canonical_split accept hedged q_s q_h LA c vc :
  let A := shrincs_forger hedged LA c vc in
  Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h None true) true =
    Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h (Some false) true) true +
    Pr' (A ∘ shrincs_logged_post_prf accept hedged q_s q_h (Some true) true) true.
Proof.
  move=> A.
  pose G := shrincs_logged_post_prf accept hedged q_s q_h.
  pose pi := fresh (G None true : nom_package) (A : nom_package).
  have hd : disj (pi ∙ (A : nom_package)) (G None true : nom_package).
  { rewrite disjC.
    exact: fresh_disjoint. }
  have prob route := canonical_probability (shrincs_rom_scheme hedged) LA c vc
    (G route true) pi hd.
  etransitivity; first exact (prob None).
  etransitivity.
  - exact: (shrincs_logged_measure_split accept hedged q_s q_h
      (pi ∙ LA) (pi ∙ c) (mcode_valid (f := pi) vc) empty_heap).
  - symmetry.
    exact (f_equal2 (fun x y : Axioms.R => x + y)
      (prob (Some false)) (prob (Some true))).
Qed.
