(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_fill

    Finite map completion keeps old values. Avoiding a fixed uniform
    output at k distinct newly filled keys has probability at most
    (1 - 1/N)^k, regardless of the initial map. *)

From Shrincs.internal.ssprove.lib Require Import prelude
  toolkit.probability toolkit.fill_avoid toolkit.fill_exchange toolkit.lossless.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Fill.
Context (K D : choice_type) (d : dist D).

Lemma dspr_fill_keep js (m tab : chMap K D) :
  tab \in dinsupp (Pr_fst (fill_code d js m)) ->
  forall k, k \notin js -> getm tab k = getm m k.
Proof.
elim: js m => [|j js ih] m.
- rewrite fill_code_nil Pr_fst_ret => /in_dunit -> k _; by [].
- rewrite fill_code_cons Pr_fst_bind // => /dinsupp_dlet [v hv ht] k.
  rewrite inE negb_or => /andP[hkj hks].
  have ht' : tab \in dinsupp (Pr_fst (fill_code d js (setm m j v)))
    by rewrite in_dinsupp.
  by rewrite (ih _ ht' k hks) setmE (negbTE hkj).
Qed.

Lemma dspr_fill_domain js (m tab : chMap K D) :
  tab \in dinsupp (Pr_fst (fill_code d js m)) ->
  forall k, k \in js -> k \in domm tab.
Proof.
elim: js m => [|j js ih] m.
- by move=> _ k; rewrite in_nil.
- rewrite fill_code_cons Pr_fst_bind // => /dinsupp_dlet [v hv ht] k hk.
  have ht' : tab \in dinsupp (Pr_fst (fill_code d js (setm m j v)))
    by rewrite in_dinsupp.
  case hk': (k \in js); first exact: ih _ ht' k hk'.
  move: hk; rewrite inE hk' orbF => /eqP heq.
  subst k.
  have hj : j \notin js by rewrite hk'.
  have he := dspr_fill_keep js (setm m j v) tab ht' j hj.
  by rewrite mem_domm he setmE eqxx.
Qed.

Lemma dspr_fill_weight (hd : LosslessCode d) js (m : chMap K D) :
  dweight (Pr_fst (fill_code d js m)) = 1.
Proof.
elim: js m => [|j js ih] m.
- by rewrite fill_code_nil Pr_fst_ret pr_dunit.
- rewrite fill_code_cons Pr_fst_bind //.
  apply: dweight_dlet_one; last by move=> v; exact: ih.
  by rewrite pr_predT; exact: hd.
Qed.

Definition dspr_avoids (ks : seq K) (y : D) (m : chMap K D) :=
  all (fun k => getm m k != Some y) ks.

Lemma dspr_avoids_present ks y (m : chMap K D) j :
  j \in ks -> getm m j = Some y -> dspr_avoids ks y m = false.
Proof.
move=> hj he; apply/negbTE/negP => /allP ha.
by have := ha j hj; rewrite he eqxx.
Qed.

End Fill.

Lemma dspr_dlet_event_le {A B : choiceType} (mu : {distr A / Axioms.R})
    (F : A -> {distr B / Axioms.R}) (E : pred A) z c :
  0 <= c -> (forall x, F x z <= (E x)%:R * c) ->
  (\dlet_(x <- mu) F x) z <= \P_[mu] E * c.
Proof.
move=> hc hf.
rewrite dletE /pr -psumZr //.
apply: le_psum; last by apply: summableZr; exact: summable_pr.
move=> x; apply/andP; split; first by rewrite mulr_ge0 ?ge0_mu.
cbn.
rewrite [(E x)%:R * mu x]mulrC -mulrA.
by apply: ler_wpM2l; [exact: ge0_mu | exact: hf].
Qed.

Lemma dspr_uniform_point (D : choice_type) (d : dist D) N
    (hN : (0 < N)%nat) (enc : 'I_N -> D) (hinj : injective enc)
    (hu : Pr_fst d = dmargin enc (uniform N).π2) (i : 'I_N) :
  Pr_fst d (enc i) = 1 / N%:R.
Proof.
rewrite hu dmarginE (@dlet_uniform _ N hN).
have he j : dunit (enc j) (enc i) = (j == i)%:R :> Axioms.R.
{ by rewrite dunit1E (inj_eq hinj). }
under eq_bigr do rewrite he.
rewrite (bigD1 i) // eqxx /=.
have -> : \sum_(j : 'I_N | j != i) (j == i)%:R = 0 :> Axioms.R.
{ apply: big1 => j hj; by rewrite (negbTE hj). }
by rewrite addr0 -pmulrn.
Qed.

Section AvoidUniform.
Context (K D : choice_type) (d : dist D) (hd : LosslessCode d)
  (N : nat) (hN : (0 < N)%nat) (enc : 'I_N -> D)
  (hinj : injective enc) (hu : Pr_fst d = dmargin enc (uniform N).π2).

Lemma dspr_uniform_avoid i :
  \P_[Pr_fst d] (predC (pred1 (enc i))) = 1 - 1 / N%:R.
Proof.
rewrite pr_predC -pr_pred1 (dspr_uniform_point D d N hN enc hinj hu i).
have hw : \P_[Pr_fst d] predT = 1 by rewrite pr_predT; exact: hd.
by rewrite hw.
Qed.

Lemma dspr_avoid_factor_ge0 : 0 <= 1 - 1 / N%:R :> Axioms.R.
Proof.
rewrite -(dspr_uniform_avoid (Ordinal hN)).
exact: ge0_pr.
Qed.

Lemma dspr_fill_avoids_le ks js (m : chMap K D) i :
  uniq js -> (forall k, k \in js -> k \in ks) ->
  Pr_fst (tab ← fill_code d js m ;; ret (dspr_avoids K D ks (enc i) tab)) true
    <= (1 - 1 / N%:R) ^+ (size js).
Proof.
elim: js m => [|j js ih] m hujs hsub.
- rewrite fill_code_nil /= expr0.
  exact: le1_mu1.
- move: hujs => /andP[hj hjs].
  rewrite fill_code_cons bind_assoc Pr_fst_bind //.
  apply: le_trans (dspr_dlet_event_le _ _ (predC (pred1 (enc i))) true
    ((1 - 1 / N%:R) ^+ size js) _ _) _.
  + by rewrite exprn_ge0 // dspr_avoid_factor_ge0.
  + move=> v.
    case hv: (v == enc i).
    * move/eqP: hv => ->.
      rewrite /predC /pred1 /= eqxx /= mul0r.
      have hz : Pr_fst (tab ← fill_code d js (setm m j (enc i)) ;;
          ret (dspr_avoids K D ks (enc i) tab)) true = 0.
      { rewrite Pr_fst_bind //.
        under eq_dlet do rewrite Pr_fst_ret.
        apply: dlet_eq0 => tab ht.
        rewrite (dspr_avoids_present K D ks (enc i) tab j) //.
        - apply: hsub; by rewrite inE eqxx.
        - by rewrite (dspr_fill_keep K D d js _ tab ht j hj) setmE eqxx. }
      by rewrite hz.
    * rewrite /predC /pred1 /= hv /= !mul1r -div1r.
      apply: (ih (setm m j v) hjs) => k hk.
      apply: hsub; by rewrite inE hk orbT.
  + by rewrite dspr_uniform_avoid /= exprS.
Qed.

End AvoidUniform.
