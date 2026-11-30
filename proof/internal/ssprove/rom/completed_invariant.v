(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.completed_invariant

    The SM-UD transcript invariant also holds at an abort. Consequently
    the deferred hidden-point bound charges all completed executions. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability fill_avoid.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud hidden_point smud_invariant completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Definition completed_preserves {A : choiceType} (P : heap -> Prop)
    (c : raw_code A) : Prop :=
  forall h, P h -> forall out,
    out \in dinsupp (completed_run c h) -> P out.2.

Lemma completed_preserves_bind {A B : choiceType} (P : heap -> Prop)
    (c : raw_code A) (k : A -> raw_code B) :
  completed_preserves P c -> (forall x, completed_preserves P (k x)) ->
  completed_preserves P (bind c k).
Proof.
move=> hc hk h hh out.
rewrite completed_run_bind => /dinsupp_dlet [[[x|] h'] hx ho].
- apply: (hk x h' (hc h hh (Some x, h') hx) out).
  by rewrite in_dinsupp.
- move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: (hc h hh (None, h') hx).
Qed.

Lemma completed_stateless_state {A : choiceType} (c : raw_code A)
    (vc : ValidCode emptym [interface] c) :
  forall h out, out \in dinsupp (completed_run c h) -> out.2 = h.
Proof.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH
                | l v k Hl Hk IH | op k Hk IH].
- move=> h out /= /in_dunit ->.
  by [].
- exfalso; exact: fhas_empty Ho.
- exfalso; exact: fhas_empty Hl.
- exfalso; exact: fhas_empty Hl.
- move=> h out /= /dinsupp_dlet [[a|] ha ho].
  + apply: (IH a h out).
    by rewrite in_dinsupp.
  + move: ho; rewrite -in_dinsupp => /in_dunit ->.
    by [].
Qed.

Lemma completed_dist_support {A B : choice_type} (d : dist A)
    (k : A -> raw_code B) h out :
  out \in dinsupp (completed_run (x ← d ;; k x) h) ->
  out.2 = h \/ exists x, out \in dinsupp (completed_run (k x) h).
Proof.
rewrite completed_run_bind => /dinsupp_dlet [[[x|] h'] hx ho].
- have hh : h' = h := completed_stateless_state d (prog_valid d) h _ hx.
  subst h'.
  right; exists x.
  by rewrite in_dinsupp.
- left.
  have hh : h' = h := completed_stateless_state d (prog_valid d) h _ hx.
  move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
  exact: hh.
Qed.

Lemma completed_preserves_link {A : choiceType} (L : Locations) (I : Interface)
    (G : raw_package) (P : heap -> Prop) (c : raw_code A)
    (vc : ValidCode L I c)
    (hw : forall (l : Location) (v : l), fhas L l ->
      forall h, P h -> P (set_heap h l v))
    (ho : forall o, fhas I o -> forall x,
      completed_preserves P (resolve G o x)) :
  completed_preserves P (code_link c G).
Proof.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH
                | l v k Hl Hk IH | op k Hk IH].
- move=> h hh out /= /in_dunit ->.
  exact: hh.
- cbn [code_link].
  exact: completed_preserves_bind (ho o Ho x) IH.
- move=> h hh out /=.
  exact: IH _ h hh out.
- move=> h hh out /=.
  exact: IH _ (hw l v Hl h hh) out.
- move=> h hh out /= /dinsupp_dlet [[x|] hx ho'].
  + apply: (IH x h hh out).
    by rewrite in_dinsupp.
  + move: ho'; rewrite -in_dinsupp => /in_dunit ->.
    exact: hh.
Qed.

Lemma completed_bind_fail {A : choiceType} (B : choice_type)
    (k : B -> raw_code A) h :
  completed_run (bind (@fail B) k) h = dunit (None, h).
Proof.
cbn [fail bind completed_run].
have heq : dcomplete (dnull : {distr B / Axioms.R}) = dunit (@None B).
{ apply: distr_ext.
  case=> [x|].
  - by rewrite dcomplete_some !dunit1E dnullE.
  - rewrite dcomplete_none dunit1E eqxx pr_predT.
    have -> : PosSum.psum (dnull : {distr B / Axioms.R}) = (0 : Axioms.R).
    { apply: psum_eq0 => x.
      exact: dnullE. }
    exact: subr0. }
by rewrite heq dlet_unit_ext.
Qed.

Lemma completed_assert (A : choice_type) b (c : raw_code A) h :
  completed_run (#assert b ;; c) h =
    if b then completed_run c h else dunit (None, h).
Proof.
case: b => //=.
exact: (completed_bind_fail A (@ret A) h).
Qed.

Section Transcript.
Context (T : thf) (C : th_T T -> bool) (q : nat).
Local Abbreviation safe := (smud_trace_safe T C q).

Lemma completed_smud_get_pp : completed_preserves safe (get_pp T).
Proof.
move=> h hh out.
rewrite /get_pp /=.
case: (get_heap h (ud_pp_loc T)) => [pp|].
- move=> /in_dunit ->.
  exact: hh.
- move=> /completed_dist_support [->|[pp hs]]; first exact: hh.
  move: hs => /in_dunit -> /=.
  apply: smud_trace_safe_put => //.
Qed.

Lemma completed_smud_read_hash (x : hash_input T) h :
  uniq (get_heap h (ud_tws_loc T)) ->
  (C x.1.2 + smud_class_count T C (get_heap h (map_loc T)) <=
    get_heap h count_loc)%nat ->
  (get_heap h count_loc <= q)%nat ->
  forall out, out \in dinsupp (completed_run (read_hash T x) h) -> safe out.2.
Proof.
move=> ht hm hc out.
have hs : safe h.
{ split => //.
  exact: leq_trans (leq_addl _ _) hm. }
rewrite /read_hash /rom_read /=.
case heq: (getm (get_heap h (map_loc T)) x) => [y|].
- move=> /in_dunit -> /=.
  exact: hs.
- move=> /completed_dist_support [->|[y hy]]; first exact: hs.
  move: hy => /in_dunit -> /=.
  rewrite /smud_trace_safe get_set_heap_eq !get_set_heap_neq //.
  split => //.
  exact: leq_trans (smud_class_count_set _ _ _ _ _) hm.
Qed.

Lemma completed_smud_query p t :
  completed_preserves safe
    (resolve (SMUD_rom T C p q false) (UQUERY, (th_T T, th_N T)) t).
Proof.
move=> h hs out.
case: hs => ht hm hc.
have hs : safe h by split.
rewrite /SMUD_rom /resolve /= coerce_kleisliE.
rewrite completed_assert.
case: (C t); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case: (~~ get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat; last by move=> /in_dunit ->.
rewrite completed_assert.
case heq: (t \notin get_heap h (ud_tws_loc T)); last by move=> /in_dunit ->.
cbn [completed_run].
move=> /completed_dist_support [->|[y hy]].
- rewrite /smud_trace_safe get_set_heap_eq !get_set_heap_neq //.
  split => //.
  by rewrite rcons_uniq ht heq.
- move: hy => /in_dunit -> /=.
  rewrite /smud_trace_safe get_set_heap_eq !get_set_heap_neq //.
  split => //.
  by rewrite rcons_uniq ht heq.
Qed.

Lemma completed_smud_reveal p :
  completed_preserves safe
    (resolve (SMUD_rom T C p q false) (UGETPP, ('unit, th_PP T)) tt).
Proof.
rewrite /SMUD_rom /resolve /= coerce_kleisliE.
apply: completed_preserves_bind completed_smud_get_pp _.
move=> pp h hh out /= /in_dunit -> /=.
apply: smud_trace_safe_put => //.
Qed.

Lemma completed_smud_eval p t m :
  completed_preserves safe
    (resolve (SMUD_rom T C p q false)
      (EVAL, (th_T T × th_M T, th_N T)) (t, m)).
Proof.
rewrite /SMUD_rom /resolve /= coerce_kleisliE.
move=> h hh out.
rewrite completed_assert.
case heq: (C t) => /=; first by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ completed_smud_get_pp _ h hh out).
move=> pp h' [ht hm hc] out'.
apply: completed_smud_read_hash => //.
by rewrite /= heq add0n.
Qed.

Lemma completed_smud_hash p x :
  completed_preserves safe
    (resolve (SMUD_rom T C p q false)
      (HASH, (hash_input T, th_N T)) x).
Proof.
move=> h hs out.
case: hs => ht hm hc.
have hs : safe h by split.
rewrite /SMUD_rom /resolve /= coerce_kleisliE /rom_charge.
cbn [bind completed_run].
case heq: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail => /in_dunit ->.
  exact: hs. }
rewrite assertD_true.
cbn [bind completed_run].
apply: completed_smud_read_hash.
- by rewrite get_set_heap_neq.
- rewrite get_set_heap_eq get_set_heap_neq //.
  apply: leq_trans (leq_add (leq_b1 _) hm) _.
  by rewrite add1n.
- by rewrite get_set_heap_eq.
Qed.

Lemma completed_smud_ideal_preserves (L : Locations) p
    (sepL : fseparate L (locations T)) {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_SMUD_rom T) c) :
  completed_preserves safe (code_link c (SMUD_rom T C p q false)).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h hh.
  have hn := notin_has_separate _ _ _ hl sepL.
  rewrite /locations domm_mkfmap !inE /= !negb_or in hn.
  case/and5P: hn => hpp ht hr hm hc.
  exact: smud_trace_safe_put ht hm hc hh.
- move=> o ho x.
  fmap_invert ho.
  + exact: completed_smud_query.
  + case: x.
    exact: completed_smud_reveal.
  + case: x => t m.
    exact: completed_smud_eval.
  + exact: completed_smud_hash.
Qed.

(** This bound includes the query transcript of aborted executions. *)
Lemma completed_smud_shadow_bad_le (N : nat) (hN : (0 < N)%nat)
    (enc : 'I_N -> th_M T) (henc : injective enc)
    (huniform : Pr_fst (th_dM T) = dmargin enc (uniform N).π2)
    (L : Locations) p (sepL : fseparate L (locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c) :
  (\dlet_(out <- completed_run (code_link c (SMUD_rom T C p q false)) empty_heap)
    Pr_fst (smud_shadow_bad T C out.2)) true <= q%:R / N%:R.
Proof.
apply: dlet_support_le; first by rewrite divr_ge0 ?ler0n.
move=> out hout.
apply: (smud_shadow_bad_le T C q N hN enc henc huniform out.2).
exact: (completed_smud_ideal_preserves L p sepL c vc empty_heap
  (smud_trace_safe_empty T C q) out hout).
Qed.

End Transcript.

