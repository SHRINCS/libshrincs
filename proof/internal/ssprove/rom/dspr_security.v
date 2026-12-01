(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_security

    A shared, bit-independent prefix is averaged with its signed terminal
    contribution before taking the positive part. The q budget is enforced
    by HASH and the single terminal DCHECK, without an adversary premise. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability toolkit.lossless.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import dspr dspr_state dspr_invariant
  dspr_numeric dspr_terminal smud_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation dspr_rom GRing.Theory Num.Theory Order.POrderTheory Order.TotalTheory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Local Opaque has_second_preimage.

Lemma dspr_dlet_signed_le {A B : choiceType} (mu : {distr A / Axioms.R})
    (F G : A -> {distr B / Axioms.R}) z (eps : Axioms.R) :
  0 <= eps ->
  (forall a, a \in dinsupp mu -> F a z - G a z <= eps) ->
  (\dlet_(a <- mu) F a) z - (\dlet_(a <- mu) G a) z <= eps.
Proof.
move=> he hf; rewrite !dletE lerBlDr addrC.
have sumF (H : A -> {distr B / Axioms.R}) : summable (fun a => mu a * H a z) := summable_mlet H mu z.
have sumC : summable (fun a => mu a * eps) by apply: summableZr; exact: summable_mu.
apply: le_trans (_ : PosSum.psum ((fun a => mu a * G a z) \+
    (fun a => mu a * eps)) <= _).
- apply: le_psum; last by apply: summableD; [exact: sumF | exact: sumC].
  move=> a; apply/andP; split; first by rewrite mulr_ge0 ?ge0_mu.
  case ha: (mu a == 0).
  + by rewrite /= (eqP ha) !mul0r addr0.
  + rewrite /= -mulrDr ler_wpM2l ?ge0_mu // -lerBlDl.
    apply: hf; by rewrite in_dinsupp ha.
- rewrite psumD //.
  + by move=> a; rewrite mulr_ge0 ?ge0_mu.
  + by move=> a; rewrite mulr_ge0 ?ge0_mu.
  + rewrite lerD2l psumZr // -[X in _ <= X]mul1r.
    apply: ler_wpM2r => //; exact: le1_mu.
Qed.

Section Canonical.
Context (T : thf) (encode : dspr.node -> th_M T)
  (C : th_T T -> bool) (p q : nat).

Lemma dspr_prefix_link (L : Locations) (U : choice_type) (c : raw_code U)
    (vc : ValidCode L (I_DSPR_prefix T) c) :
  code_link c (DSPR_rom T encode C p q true) =
  code_link c (DSPR_rom T encode C p q false).
Proof.
elim: vc => [x|o x k ho vk ih|l k hl vk ih|l x k hl vk ih|op k vk ih] /=.
- reflexivity.
- apply: bind_cong.
  + fmap_invert ho; simplify_linking; reflexivity.
  + apply: functional_extensionality => y; exact: ih.
- congr getr; apply: functional_extensionality => y; exact: ih.
- by rewrite ih.
- congr sampler; apply: functional_extensionality => y; exact: ih.
Qed.

Context (B : package (I_DSPR_prefix T) dspr.candidate_export).
Let G b := DSPR_rom T encode C p q b.
Let A := measure T B.
Let pi := fresh (G true : nom_package) (A : nom_package).
Let c := pi ∙ resolve B (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt.

Lemma dspr_measure_probability b :
  Pr' (A ∘ G b)%sep true =
  dfst (Pr_code (candidate ← code_link c (G b) ;;
    check_body T encode q b candidate) empty_heap) true.
Proof.
have hd : disj (pi ∙ (A : nom_package)) (G b : nom_package).
{ have ht : disj (pi ∙ (A : nom_package)) (G true : nom_package)
    by rewrite disjC; exact: fresh_disjoint.
  exact: ht. }
rewrite -{1}(@rename_alpha _ (A : nom_package) pi).
rewrite /Pr' -(link_sep_link hd) Pr_Pr_code resolve_link.
rewrite -rename_resolve /A /measure /resolve /= coerce_kleisliE
  mcode_bind code_link_bind.
congr (dfst (Pr_code _ empty_heap) true).
apply: bind_cong; first reflexivity.
apply: functional_extensionality => candidate.
cbn [rename rename_code_def code_link].
simplify_linking.
change (bind (check_body T encode q b candidate) (fun x => ret x) =
  check_body T encode q b candidate).
exact: bind_ret.
Qed.

Lemma dspr_prefix_valid : ValidCode (pi ∙ loc B) (I_DSPR_prefix T) c.
Proof.
apply: mcode_valid.
eapply valid_resolve; first exact: pack_valid.
by fmap_solve.
Qed.

Lemma dspr_prefix_separate : fseparate (pi ∙ loc B : Locations) (locations T).
Proof.
rewrite fseparate_disj.
change (disj (pi ∙ (A : nom_package)) (G true : nom_package)).
by rewrite disjC; exact: fresh_disjoint.
Qed.

Lemma dspr_canonical_signed :
  Pr' (A ∘ G true)%sep true - Pr' (A ∘ G false)%sep true =
  (\dlet_(out <- Pr_code (code_link c (G true)) empty_heap)
    dfst (Pr_code (check_body T encode q true out.1) out.2)) true -
  (\dlet_(out <- Pr_code (code_link c (G true)) empty_heap)
    dfst (Pr_code (check_body T encode q false out.1) out.2)) true.
Proof.
have hc := dspr_prefix_link _ _ _ dspr_prefix_valid.
have ht := dspr_measure_probability true.
have hf := dspr_measure_probability false.
have he := congr1
  (fun prefix => dfst (Pr_code (candidate ← prefix ;;
    check_body T encode q false candidate) empty_heap) true) (esym hc).
have hf' := eq_trans hf he.
have hs := congr2 (fun a b : Axioms.R => a-b) ht hf'.
apply: eq_trans hs _.
by rewrite !Pr_code_bind !dfst_dlet_commut.
Qed.

Context (he : injective encode) (hd : LosslessCode (th_dN T))
  (N : nat) (hN : (1 < N)%nat) (hcard : #|dspr.finite_node| = N)
  (enc : 'I_N -> th_N T) (hinj : injective enc)
  (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).

Theorem dspr_rom_exact_bound :
  dspr_rom.AdvOf (fun b => G b) B <= dspr_U N (q-1).
Proof.
rewrite /dspr_rom.AdvOf /dspr.success_gap dspr_canonical_signed ge_max.
apply/andP; split; first by rewrite /dspr_U le_max lexx.
apply: dspr_dlet_signed_le; first by rewrite /dspr_U le_max lexx.
move=> out hout.
apply: (dspr_terminal_bound T encode he C q N hN hcard hd enc hinj hu).
exact: (dspr_prefix_preserves T encode C p q N enc hu true _ dspr_prefix_separate
  c dspr_prefix_valid empty_heap (dspr_state_empty T encode C N enc) out hout).
Qed.

Theorem dspr_rom_bound :
  dspr_rom.AdvOf (fun b => G b) B <= 2 * (q-1)%:R / N%:R.
Proof. exact: le_trans dspr_rom_exact_bound (dspr_U_linear N (q-1) hN). Qed.

End Canonical.
