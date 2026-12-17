(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.recheck

    Parameterize terminal freshness across the SLH games and reductions.
    Keep GEN and SIGN unchanged. Immediately before CHECK, give the old
    membership test a list containing the candidate message exactly when
    the predicate refuses it. No prefix computation sees this list. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition slh_freshness : Type :=
  seq slh_message -> slh_message * slh_signature -> bool.

Definition slh_allow_repeat : slh_freshness := fun _ _ => true.

Definition slh_check_op := mkopsig slh_CHECK (slh_message × slh_signature) 'bool.

Definition slh_recheck_body (fresh : slh_freshness)
    (cand : slh_message * slh_signature) (check : raw_code 'bool) :=
  log ← get slh_log_loc ;;
  #put slh_log_loc := (if fresh log cand then [::] else [:: cand.1]) ;;
  check.

Section Recheck.
Context {I : Interface} (P : package I slh_interface)
  (hp : loc P = slh_locations) (fresh : slh_freshness).

Lemma slh_recheck_valid o x :
  fhas slh_interface o ->
  ValidCode slh_locations I (resolve P o x).
Proof.
  move=> ho.
  rewrite -hp.
  exact: valid_resolve (pack_valid P) ho.
Qed.

Definition slh_recheck : package I slh_interface.
Proof.
  notypeclasses refine [package slh_locations;
    [ slh_GEN ] : { 'unit ~> slh_public_key } (x) {
      resolve P (mkopsig slh_GEN 'unit slh_public_key) x };
    [ slh_SIGN ] : { slh_message ~> 'option slh_signature } (cm) {
      resolve P (mkopsig slh_SIGN slh_message ('option slh_signature)) cm };
    [ slh_CHECK ] : { slh_message × slh_signature ~> 'bool } (c) {
      slh_recheck_body fresh c (resolve P slh_check_op c) }
  ].
  repeat eapply valid_package_cons.
  - exact: valid_empty_package.
  - move=> c. rewrite /slh_recheck_body.
    apply: valid_getr; first by fmap_solve.
    move=> log. apply: valid_putr; first by fmap_solve.
    apply: (slh_recheck_valid slh_check_op c). by fmap_solve.
  - move=> cm.
    apply: (slh_recheck_valid (mkopsig slh_SIGN slh_message ('option slh_signature)) cm).
    by fmap_solve.
  - move=> x.
    apply: (slh_recheck_valid (mkopsig slh_GEN 'unit slh_public_key) x).
    by fmap_solve.
Defined.

Lemma slh_recheck_prefix o x :
  fhas slh_prefix o ->
  resolve slh_recheck o x = resolve P o x.
Proof.
  move=> ho.
  by fmap_invert ho; rewrite /slh_recheck /resolve /= coerce_kleisliE.
Qed.

Lemma slh_recheck_check c :
  resolve slh_recheck slh_check_op c =
    slh_recheck_body fresh c (resolve P slh_check_op c).
Proof. by rewrite /slh_recheck /slh_check_op /resolve /= coerce_kleisliE. Qed.

End Recheck.

Definition slh_log_stable inv :=
  get_pre_cond slh_log_loc inv /\
  forall log, put_pre_cond slh_log_loc log inv.

Lemma r_slh_recheck inv fresh cand c0 c1 :
  slh_log_stable inv ->
  (⊢ ⦃ fun '(s0,s1) => inv (s0,s1) ⦄ c0 ≈ c1
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ inv (s0,s1) ⦄) ->
  ⊢ ⦃ fun '(s0,s1) => inv (s0,s1) ⦄
    slh_recheck_body fresh cand c0 ≈ slh_recheck_body fresh cand c1
    ⦃ fun '(v0,s0) '(v1,s1) => v0=v1 /\ inv (s0,s1) ⦄.
Proof.
  move=> [hr hw] hc.
  rewrite /slh_recheck_body.
  eapply r_get_sync_pre; first exact hr.
  move=> log.
  eapply r_put_sync_inv; last exact hc.
  exact: hw.
Qed.

Lemma slh_recheck_link fresh cand check G :
  code_link (slh_recheck_body fresh cand check) G =
  slh_recheck_body fresh cand (code_link check G).
Proof. by []. Qed.

(** This operation commutes with linking to a service. Thus the original
    three handler couplings suffice even for the new freshness test. *)
Lemma slh_recheck_reduction {I} (P : game slh_interface)
    (R : package I slh_interface) (G : game I) hp hr fresh inv :
  fseparate slh_locations (loc G) ->
  Invariant slh_locations (unionm slh_locations (loc G)) inv ->
  slh_log_stable inv ->
  eq_up_to_inv slh_interface inv P (link R G) ->
  perfect slh_interface (slh_recheck P hp fresh) (slh_recheck R hr fresh ∘ G).
Proof.
  move=> hd hi hs he.
  have hd' : disj (slh_recheck R hr fresh : nom_package) (G : nom_package).
  { by rewrite -fseparate_disj. }
  rewrite -(share_link_sep_link hd').
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ inv); first exact hi.
  move=> id S T x ho.
  have h := he id S T x ho.
  rewrite resolve_link in h.
  rewrite resolve_link.
  fmap_invert ho.
  - rewrite !slh_recheck_prefix; (exact h || fmap_solve).
  - rewrite !slh_recheck_prefix; (exact h || fmap_solve).
  - rewrite !slh_recheck_check slh_recheck_link.
    exact: r_slh_recheck hs h.
Qed.

Lemma slh_recheck_games (P Q : game slh_interface) hp hq fresh inv :
  Invariant slh_locations slh_locations inv ->
  slh_log_stable inv ->
  eq_up_to_inv slh_interface inv P Q ->
  perfect slh_interface (slh_recheck P hp fresh) (slh_recheck Q hq fresh).
Proof.
  move=> hi hs he.
  eapply prove_perfect.
  eapply (eq_rel_perf_ind _ _ inv); first exact hi.
  move=> id S T x ho.
  have h := he id S T x ho.
  fmap_invert ho.
  - rewrite !slh_recheck_prefix; (exact h || fmap_solve).
  - rewrite !slh_recheck_prefix; (exact h || fmap_solve).
  - rewrite !slh_recheck_check.
    exact: r_slh_recheck hs h.
Qed.

Lemma slh_recheck_eq (P Q : game slh_interface) hp hq fresh :
  (forall o x, fhas slh_interface o -> resolve P o x = resolve Q o x) ->
  perfect slh_interface (slh_recheck P hp fresh) (slh_recheck Q hq fresh).
Proof.
  move=> he.
  apply: (slh_recheck_games _ _ _ _ _ (fun '(h0,h1) => h0 = h1)).
  - ssprove_invariant.
  - split; [by move=> h0 h1 -> | by move=> log h0 h1 ->].
  - move=> id S T x ho.
    rewrite (he (id,(S,T)) x ho).
    eapply rpost_weaken_rule; first apply rreflexivity_rule.
    by move=> [a h0] [b h1] [= -> ->].
Qed.
