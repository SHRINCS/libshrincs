(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_invariant

    The ideal SM-UD transcript contains distinct target tweaks and at most
    q table entries in their static class. Collection evaluations outside
    that class do not consume this allowance. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability reprogram_sep fill_avoid.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud hidden_point.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Definition preserves_state {A : choiceType} (P : heap -> Prop)
    (c : raw_code A) : Prop :=
  forall h, P h -> forall out,
    out \in dinsupp (Pr_code c h) -> P out.2.

Lemma preserves_state_bind {A B : choiceType} (P : heap -> Prop)
    (c : raw_code A) (k : A -> raw_code B) :
  preserves_state P c -> (forall x, preserves_state P (k x)) ->
  preserves_state P (bind c k).
Proof.
move=> hc hk h hh out.
rewrite Pr_code_bind => /dinsupp_dlet [[x h'] hx ho].
apply: (hk x h' (hc h hh (x, h') hx) out).
by rewrite in_dinsupp.
Qed.

Lemma stateless_support {A B : choice_type} (d : dist A)
    (k : A -> raw_code B) h out :
  out \in dinsupp (Pr_code (x ← d ;; k x) h) ->
  exists x, out \in dinsupp (Pr_code (k x) h).
Proof.
rewrite (Pr_code_fst (prog_valid d)) => /dinsupp_dlet [x hx ho].
exists x.
by rewrite in_dinsupp.
Qed.

Lemma preserves_state_link {A : choiceType} (L : Locations) (I : Interface)
    (G : raw_package) (P : heap -> Prop) (c : raw_code A)
    (vc : ValidCode L I c)
    (hw : forall (l : Location) (v : l), fhas L l ->
      forall h, P h -> P (set_heap h l v))
    (ho : forall o, fhas I o -> forall x,
      preserves_state P (resolve G o x)) :
  preserves_state P (code_link c G).
Proof.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH
                | l v k Hl Hk IH | op k Hk IH].
- move=> h hh out.
  rewrite /= Pr_code_ret => /in_dunit ->.
  exact: hh.
- cbn [code_link].
  exact: preserves_state_bind (ho o Ho x) IH.
- move=> h hh out.
  rewrite /= Pr_code_get.
  exact: IH _ h hh out.
- move=> h hh out.
  rewrite /= Pr_code_put.
  exact: IH _ (hw l v Hl h hh) out.
- move=> h hh out.
  rewrite /= Pr_code_sample => /dinsupp_dlet [x hx ho'].
  apply: (IH x h hh out).
  by rewrite in_dinsupp.
Qed.

Lemma dlet_support_le {A B : choiceType} (mu : {distr A / Axioms.R})
    (F : A -> {distr B / Axioms.R}) z (c : Axioms.R) :
  0 <= c ->
  (forall x, x \in dinsupp mu -> F x z <= c) ->
  (\dlet_(x <- mu) F x) z <= c.
Proof.
move=> hc hf.
set F' := fun x => if x \in dinsupp mu then F x else dnull.
have heq : (\dlet_(x <- mu) F x) = (\dlet_(x <- mu) F' x).
{ apply: distr_ext.
  apply: eq_in_dlet => // x hx z'.
  by rewrite /F' hx. }
rewrite heq.
have hb := dlet_diff_le mu F' (fun _ => dnull) z c hc.
have hz : (\dlet_(_ <- mu) dnull) z = 0.
{ apply: dlet_at0 => x.
  exact: dnullE. }
rewrite hz subr0 in hb.
apply: le_trans (ler_norm _) (hb _).
move=> x.
rewrite /F' dnullE subr0.
case hx: (x \in dinsupp mu).
- rewrite ger0_norm ?ge0_mu //.
  exact: hf x hx.
- by rewrite dnullE normr0.
Qed.

Section Transcript.
Context (T : thf) (C : th_T T -> bool) (q : nat).

Definition smud_class_count (m : chMap (hash_input T) (th_N T)) : nat :=
  count (fun x => C x.1.2) (domm m).

Definition smud_trace_safe (h : heap) : Prop :=
  [ /\ uniq (get_heap h (ud_tws_loc T)),
       (smud_class_count (get_heap h (map_loc T)) <=
         get_heap h count_loc)%nat &
       (get_heap h count_loc <= q)%nat ].

Lemma smud_trace_safe_empty : smud_trace_safe empty_heap.
Proof.
split => //.
by rewrite /smud_class_count domm0.
Qed.

Lemma smud_class_count_set m (x : hash_input T) y :
  (smud_class_count (setm m x y) <= C x.1.2 + smud_class_count m)%nat.
Proof.
rewrite /smud_class_count domm_set count_fsetU1.
apply: leq_add => //.
by case: (x \notin domm m); case: (C x.1.2).
Qed.

Lemma smud_trace_safe_put (h : heap) (l : Location) (v : l) :
  l.1 != (ud_tws_loc T).1 -> l.1 != (map_loc T).1 ->
  l.1 != count_loc.1 -> smud_trace_safe h ->
  smud_trace_safe (set_heap h l v).
Proof.
move=> ht hm hc hs.
move: hs.
by rewrite /smud_trace_safe !get_set_heap_neq // eq_sym.
Qed.

Lemma smud_get_pp_preserves : preserves_state smud_trace_safe (get_pp T).
Proof.
move=> h hh out.
rewrite /get_pp Pr_code_get.
case: (get_heap h (ud_pp_loc T)) => [pp|].
- rewrite Pr_code_ret => /in_dunit ->.
  exact: hh.
- move=> /stateless_support [pp].
  rewrite Pr_code_put Pr_code_ret => /in_dunit -> /=.
  apply: smud_trace_safe_put => //.
Qed.

Lemma smud_read_hash_safe (x : hash_input T) h :
  uniq (get_heap h (ud_tws_loc T)) ->
  (C x.1.2 + smud_class_count (get_heap h (map_loc T)) <=
    get_heap h count_loc)%nat ->
  (get_heap h count_loc <= q)%nat ->
  forall out, out \in dinsupp (Pr_code (read_hash T x) h) ->
    smud_trace_safe out.2.
Proof.
move=> ht hm hc out.
rewrite /read_hash /rom_read Pr_code_get.
case heq: (getm (get_heap h (map_loc T)) x) => [y|].
- rewrite Pr_code_ret => /in_dunit -> /=.
  split => //.
  exact: leq_trans (leq_addl _ _) hm.
- move=> /stateless_support [y].
  rewrite Pr_code_put Pr_code_ret => /in_dunit -> /=.
  rewrite /smud_trace_safe get_set_heap_eq !get_set_heap_neq //.
  split => //.
  exact: leq_trans (smud_class_count_set _ _ _) hm.
Qed.

Lemma smud_query_preserves p t :
  preserves_state smud_trace_safe
    (resolve (SMUD_rom T C p q false) (UQUERY, (th_T T, th_N T)) t).
Proof.
move=> h [ht hm hc] out.
rewrite /SMUD_rom /resolve /= coerce_kleisliE.
case: (C t) => /=; last first.
{ by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx. }
rewrite Pr_code_get.
case: (get_heap h ud_rev_loc) => /=; first
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite Pr_code_get.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat => /=; last
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
case heq: (t \notin get_heap h (ud_tws_loc T)) => /=; last
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite Pr_code_put => /stateless_support [y].
rewrite Pr_code_ret => /in_dunit -> /=.
rewrite /smud_trace_safe get_set_heap_eq !get_set_heap_neq //.
split => //.
by rewrite rcons_uniq ht heq.
Qed.

Lemma smud_reveal_preserves p :
  preserves_state smud_trace_safe
    (resolve (SMUD_rom T C p q false) (UGETPP, ('unit, th_PP T)) tt).
Proof.
rewrite /SMUD_rom /resolve /= coerce_kleisliE.
apply: preserves_state_bind smud_get_pp_preserves _.
move=> pp h hh out.
rewrite Pr_code_put Pr_code_ret => /in_dunit -> /=.
apply: smud_trace_safe_put => //.
Qed.

Lemma smud_eval_preserves p t m :
  preserves_state smud_trace_safe
    (resolve (SMUD_rom T C p q false)
      (EVAL, (th_T T × th_M T, th_N T)) (t, m)).
Proof.
rewrite /SMUD_rom /resolve /= coerce_kleisliE.
case heq: (C t) => /=.
- move=> h hh out.
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
- apply: preserves_state_bind smud_get_pp_preserves _.
  move=> pp h [ht hm hc] out.
  apply: smud_read_hash_safe => //.
  by rewrite /= heq add0n.
Qed.

Lemma smud_hash_preserves p x :
  preserves_state smud_trace_safe
    (resolve (SMUD_rom T C p q false)
      (HASH, (hash_input T, th_N T)) x).
Proof.
move=> h [ht hm hc] out.
rewrite /SMUD_rom /resolve /= coerce_kleisliE /rom_charge.
rewrite Pr_code_get.
case heq: (get_heap h count_loc < q)%nat => /=; last
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite Pr_code_put.
apply: smud_read_hash_safe.
- by rewrite get_set_heap_neq.
- rewrite get_set_heap_eq get_set_heap_neq //.
  apply: leq_trans (leq_add (leq_b1 _) hm) _.
  by rewrite add1n.
- by rewrite get_set_heap_eq.
Qed.

Lemma smud_ideal_preserves (L : Locations) p
    (sepL : fseparate L (locations T)) {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMUD_rom T) c) :
  preserves_state smud_trace_safe (code_link c (SMUD_rom T C p q false)).
Proof.
apply: preserves_state_link vc _ _.
- move=> l v hl h hh.
  have hn := notin_has_separate _ _ _ hl sepL.
  rewrite /locations domm_mkfmap !inE /= !negb_or in hn.
  case/and5P: hn => hpp ht hr hm hc.
  exact: smud_trace_safe_put ht hm hc hh.
- move=> o ho x.
  fmap_invert ho.
  + exact: smud_query_preserves.
  + case: x.
    exact: smud_reveal_preserves.
  + case: x => t m.
    exact: smud_eval_preserves.
  + exact: smud_hash_preserves.
Qed.

Definition smud_queries (h : heap) : seq (th_T T × th_M T) :=
  [seq (x.1.2, x.2) | x <- domm (get_heap h (map_loc T)) & C x.1.2].

Lemma smud_queries_size h :
  smud_trace_safe h -> (size (smud_queries h) <= q)%nat.
Proof.
move=> [ht hm hc].
rewrite /smud_queries size_map size_filter.
exact: leq_trans hm hc.
Qed.

Definition smud_shadow_bad (h : heap) : raw_code 'bool :=
  sd ← fill_code (th_dM T) (get_heap h (ud_tws_loc T)) emptym ;;
  ret (hidden_query_bad (th_T T) (th_M T) (smud_queries h) sd).

Lemma smud_shadow_bad_le (N : nat) (hN : (0 < N)%nat)
    (enc : 'I_N -> th_M T) (henc : injective enc)
    (huniform : Pr_fst (th_dM T) = dmargin enc (uniform N).π2) h :
  smud_trace_safe h ->
  Pr_fst (smud_shadow_bad h) true <= q%:R / N%:R.
Proof.
move=> hs.
case: hs => ht hm hc.
apply: le_trans (hidden_query_bad_le (th_T T) (th_M T)
  N hN (th_dM T) enc henc huniform _ _ ht) _.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
exact: smud_queries_size (And3 ht hm hc).
Qed.

(** Hidden inputs are sampled after the entire ideal transcript, so this
    estimate permits adaptive oracle choices and arbitrary aborts. The
    real/ideal coupling is a separate obligation. *)
Lemma smud_ideal_shadow_bad_le (N : nat) (hN : (0 < N)%nat)
    (enc : 'I_N -> th_M T) (henc : injective enc)
    (huniform : Pr_fst (th_dM T) = dmargin enc (uniform N).π2)
    (L : Locations) p (sepL : fseparate L (locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c) :
  (\dlet_(out <- Pr_code (code_link c (SMUD_rom T C p q false)) empty_heap)
    Pr_fst (smud_shadow_bad out.2)) true <= q%:R / N%:R.
Proof.
apply: dlet_support_le; first by rewrite divr_ge0 ?ler0n.
move=> out hout.
apply: (smud_shadow_bad_le N hN enc henc huniform out.2).
exact: (smud_ideal_preserves L p sepL c vc empty_heap
  smud_trace_safe_empty out hout).
Qed.

End Transcript.
