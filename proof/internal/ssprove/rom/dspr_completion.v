(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_completion

    The terminal finite slice is total and extends the old lazy table.
    Its option-valued predicate is therefore the concrete whole-function
    second-preimage predicate. Fresh entries give the absence bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude
  toolkit.probability toolkit.fill_avoid toolkit.lossless.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import dspr_fill.
From mathcomp Require Import reals distr realsum.

Import PackageNotation dspr_rom GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Completion.
Context (T : thf) (encode : dspr.node -> th_M T).

Lemma dspr_slice_mem pp t (x : dspr.node) :
  ((pp,t),encode x) \in slice_keys T encode pp t.
Proof.
rewrite /slice_keys in_fset; apply/mapP.
exists x; last reflexivity.
have hx : x \in (enum dspr.finite_node : seq dspr.finite_node) by apply: mem_enum.
exact: hx.
Qed.

Lemma dspr_missing_uniq pp t tab : uniq (missing_keys T encode pp t tab).
Proof. apply: filter_uniq; exact: uniq_fset. Qed.

Lemma dspr_fill_extends pp t tab tab' :
  tab' \in dinsupp (Pr_fst (fill_code (th_dN T) (missing_keys T encode pp t tab) tab)) ->
  forall z y, getm tab z = Some y -> getm tab' z = Some y.
Proof.
move=> ht z y hz.
have hn : z \notin missing_keys T encode pp t tab.
{ by rewrite /missing_keys mem_filter mem_domm hz. }
by rewrite (dspr_fill_keep _ _ _ _ _ _ ht z hn).
Qed.

Lemma dspr_fill_total pp t tab tab' :
  tab' \in dinsupp (Pr_fst (fill_code (th_dN T) (missing_keys T encode pp t tab) tab)) ->
  forall x : dspr.node, ((pp,t),encode x) \in domm tab'.
Proof.
move=> ht x.
case hx: (getm tab ((pp,t),encode x)) => [y|].
- by rewrite mem_domm (dspr_fill_extends pp t tab tab' ht _ _ hx).
- apply: (dspr_fill_domain _ _ _ _ _ _ ht).
  by rewrite /missing_keys mem_filter mem_domm hx dspr_slice_mem.
Qed.

Lemma dspr_table_faithful pp t tab (default : th_N T) x :
  (forall z : dspr.node, ((pp,t),encode z) \in domm tab) ->
  table_second_preimage T encode tab pp t x =
  @dspr.second_preimage dspr.finite_node _
    (fun z => odflt default (getm tab ((pp,t),encode z))) x.
Proof.
move=> ht.
rewrite /table_second_preimage /dspr.second_preimage.
apply: eq_existsb => z.
have hz := ht z; have hx := ht x.
move: hz hx; rewrite !mem_domm.
case: (getm tab ((pp,t),encode z)) => [v|] //.
by case: (getm tab ((pp,t),encode x)) => [w|].
Qed.

Lemma dspr_second_run pp t x h :
  Pr_code (has_second_preimage T encode pp t x) h =
  \dlet_(tab <- Pr_fst (fill_code (th_dN T)
    (missing_keys T encode pp t (get_heap h (map_loc T))) (get_heap h (map_loc T))))
    dunit (table_second_preimage T encode tab pp t x, set_heap h (map_loc T) tab).
Proof.
rewrite /has_second_preimage /complete_slice.
cbn [bind].
rewrite Pr_code_get bind_assoc (Pr_code_fst (fill_code_valid _ _ _ _ _)).
apply: eq_dlet => tab.
by rewrite /= Pr_code_put Pr_code_get get_set_heap_eq Pr_code_ret.
Qed.

Lemma dspr_second_output pp t x h :
  dfst (Pr_code (has_second_preimage T encode pp t x) h) =
  Pr_fst (tab ← fill_code (th_dN T)
      (missing_keys T encode pp t (get_heap h (map_loc T))) (get_heap h (map_loc T)) ;;
    ret (table_second_preimage T encode tab pp t x)).
Proof.
rewrite dspr_second_run dfst_dlet_commut Pr_fst_bind //.
apply: eq_dlet => tab.
by rewrite Pr_fst_ret dmarginE dlet_unit_ext.
Qed.

Lemma dspr_second_weight (hd : LosslessCode (th_dN T)) pp t x h :
  dweight (Pr_code (has_second_preimage T encode pp t x) h) = 1.
Proof.
rewrite dspr_second_run.
apply: dweight_dlet_one; first exact: dspr_fill_weight.
by move=> tab; rewrite pr_dunit.
Qed.

Lemma dspr_second_avoids pp t tab tab' x y :
  getm tab ((pp,t),encode x) = Some y ->
  tab' \in dinsupp (Pr_fst (fill_code (th_dN T) (missing_keys T encode pp t tab) tab)) ->
  ~~ table_second_preimage T encode tab' pp t x ->
  dspr_avoids (hash_input T) (th_N T) (missing_keys T encode pp t tab) y tab'.
Proof.
move=> hx ht hs; apply/allP => k hk.
move: hk; rewrite /missing_keys mem_filter => /andP[hn hk].
move: hk; rewrite /slice_keys in_fset => /mapP[z _ he].
subst k.
have hzx : z != x.
{ apply/negP => /eqP he; subst z.
  by move: hn; rewrite mem_domm hx. }
apply/negP => /eqP hy.
have hsp : table_second_preimage T encode tab' pp t x.
{ apply/existsP; exists z.
  by rewrite hzx /= hy (dspr_fill_extends pp t tab tab' ht _ _ hx) eqxx. }
by move: hs; rewrite hsp.
Qed.

Context (hd : LosslessCode (th_dN T)) (N : nat) (hN : (0 < N)%nat)
  (enc : 'I_N -> th_N T) (hinj : injective enc)
  (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).

Lemma dspr_second_absence pp t x h i :
  getm (get_heap h (map_loc T)) ((pp,t),encode x) = Some (enc i) ->
  dfst (Pr_code (has_second_preimage T encode pp t x) h) false <=
    (1 - 1 / N%:R) ^+ size (missing_keys T encode pp t (get_heap h (map_loc T))).
Proof.
move=> hx.
rewrite dspr_second_output.
apply: le_trans (_ : Pr_fst (tab ← fill_code (th_dN T)
    (missing_keys T encode pp t (get_heap h (map_loc T))) (get_heap h (map_loc T)) ;;
    ret (dspr_avoids (hash_input T) (th_N T)
      (missing_keys T encode pp t (get_heap h (map_loc T))) (enc i) tab)) true <= _).
- rewrite !Pr_fst_bind //.
  under eq_dlet do rewrite Pr_fst_ret.
  under [in X in _ <= X]eq_dlet do rewrite Pr_fst_ret.
  rewrite !pr_pred1 [in X in X <= _]pr_dmargin [in X in _ <= X]pr_dmargin.
  apply: le_in_pr => tab ht.
  rewrite !inE eqbF_neg eqb_id => hs.
  apply: dspr_second_avoids hx _ hs.
  by rewrite /fill_code Pr_fst_bind.
- apply: (dspr_fill_avoids_le _ _ _ hd N hN enc hinj hu).
  + exact: dspr_missing_uniq.
  + by [].
Qed.

End Completion.
