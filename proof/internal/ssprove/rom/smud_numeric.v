(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_numeric

    The ideal shadow transcript has distinct target tweaks and at most q
    recorded HASH queries. These properties also hold on aborted runs. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_invariant
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow.
#[local] Open Scope package_scope.

Section Numeric.
Context (T : thf) (C : th_T T -> bool) (q : nat).

Definition numeric (h : heap) : Prop :=
  [/\ uniq [seq pl.1.1.2 | pl <- get_heap h (plants_loc T)],
    (size (get_heap h (queries_loc T)) <= get_heap h count_loc)%nat &
    (get_heap h count_loc <= q)%nat].

Definition numeric_inv (h : heap) : Prop := shadow_inv T C h /\ numeric h.

Lemma numeric_put h (l : Location) (v : l) :
  l.1 != (plants_loc T).1 -> l.1 != (queries_loc T).1 ->
  l.1 != count_loc.1 -> numeric h -> numeric (set_heap h l v).
Proof.
move=> hp hq hc.
by rewrite /numeric !get_set_heap_neq // eq_sym.
Qed.

Lemma numeric_read x : completed_preserves numeric (read_hash T x).
Proof.
move=> h hn out.
rewrite /read_hash /rom_read /=.
case: (getm (get_heap h (map_loc T)) x) => [y|].
- by move=> /in_dunit ->.
- move=> /completed_dist_support [->|[y hy]]; first exact: hn.
  move: hy => /in_dunit -> /=.
  apply: numeric_put => //.
Qed.

Lemma numeric_get_pp : completed_preserves numeric (get_pp T).
Proof.
apply: completed_get_pp_frame => h pp hn.
apply: numeric_put => //.
Qed.

Lemma fresh_plant_tweak h t : shadow_inv T C h ->
  t \notin get_heap h (ud_tws_loc T) ->
  t \notin [seq pl.1.1.2 | pl <- get_heap h (plants_loc T)].
Proof.
move=> [hp _] ht.
apply/negP => /mapP [pl hpl he].
have [hpt _] := hp pl hpl.
by move: ht; rewrite he hpt.
Qed.

Lemma numeric_query p t h : numeric_inv h -> forall out,
  out \in dinsupp (completed_run (query_body T C p false t) h) -> numeric out.2.
Proof.
move=> [hi hn] out.
rewrite /query_body !completed_assert.
case: (C t); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite completed_assert.
case: (~~ get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [completed_run].
rewrite !completed_assert.
case: (size (get_heap h (ud_tws_loc T)) < p)%nat; last by move=> /in_dunit ->.
case ht: (t \notin get_heap h (ud_tws_loc T)); last by move=> /in_dunit ->.
cbn [completed_run].
set s := set_heap h (ud_tws_loc T) (rcons (get_heap h (ud_tws_loc T)) t).
have hs : numeric s by apply: numeric_put => //.
have hf : t \notin [seq pl.1.1.2 | pl <- get_heap s (plants_loc T)].
{ rewrite /s get_set_heap_neq //.
  exact: fresh_plant_tweak hi ht. }
have hp : completed_preserves
    (fun s => numeric s /\ t \notin [seq pl.1.1.2 | pl <- get_heap s (plants_loc T)])
    (get_pp T).
{ apply: completed_get_pp_frame => s' pp [hs' hf'].
  split.
  - apply: numeric_put => //.
  - by rewrite get_set_heap_neq. }
rewrite completed_run_bind => /dinsupp_dlet [[[pp|] s'] hpp ho].
- have [hs' hf'] := hp s (conj hs hf) (Some pp, s') hpp.
  move: ho; rewrite -in_dinsupp => /completed_dist_support [->|[x hx]];
    first exact: hs'.
  move: hx => /completed_dist_support [->|[y hy]]; first exact: hs'.
  move: hy => /in_dunit -> /=.
  move: hs' => [hu hcnt hq].
  rewrite /numeric get_set_heap_eq !get_set_heap_neq //.
  split => //.
  by rewrite /= hf' hu.
- have [hs' _] := hp s (conj hs hf) (None, s') hpp.
  by move: ho; rewrite -in_dinsupp => /in_dunit ->.
Qed.

Lemma numeric_reveal :
  completed_preserves numeric (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind numeric_get_pp _.
move=> pp h hn out /= /in_dunit -> /=.
apply: numeric_put => //.
Qed.

Lemma numeric_eval t m :
  completed_preserves numeric
    (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)).
Proof.
move=> h hn out.
rewrite completed_assert.
case: (~~ C t); last by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ numeric_get_pp _ h hn out).
move=> pp.
exact: numeric_read.
Qed.

Lemma numeric_hash x : completed_preserves numeric (hash_body T C q x).
Proof.
move=> h hn out.
have [hu hcnt hq] := hn.
rewrite /hash_body /rom_charge.
cbn [bind completed_run].
case hcap: (get_heap h count_loc < q)%nat; last first.
{ rewrite assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite assertD_true.
cbn [bind completed_run].
apply: numeric_read.
rewrite /numeric get_set_heap_eq !(get_set_heap_neq _ (queries_loc T)) //.
rewrite get_set_heap_eq !(get_set_heap_neq _ count_loc) //.
split => //.
case: (C x.1.2) => /=.
- exact: hcnt.
- exact: leq_trans hcnt (leqnSn _).
Qed.

Lemma numeric_oracle p (o : opsig) (x : src o) :
  fhas (I_SMUD_rom T) o ->
  completed_preserves numeric_inv (resolve (shadow_game T C p q false) o x).
Proof.
move=> ho h [hi hn] out hout.
split; first exact: (shadow_ideal_inv T C p q o x ho h hi out hout).
fmap_invert ho.
- rewrite shadow_query_resolve in hout.
  exact: (numeric_query p x h (conj hi hn) out hout).
- case: x in hout *.
  rewrite /shadow_game /resolve /= coerce_kleisliE in hout.
  exact: (numeric_reveal h hn out hout).
- case: x => t m in hout *.
  rewrite /shadow_game /resolve /= coerce_kleisliE in hout.
  exact: (numeric_eval t m h hn out hout).
- rewrite /shadow_game /resolve /= coerce_kleisliE in hout.
  exact: (numeric_hash x h hn out hout).
Qed.

Lemma numeric_adaptive (L : Locations) p
    (sepL : fseparate L (smud_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMUD_rom T) c) :
  completed_preserves numeric_inv (code_link c (shadow_game T C p q false)).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h [hi hn].
  have hs := notin_has_separate _ _ _ hl sepL.
  have hnot (l' : Location) : fhas (smud_shadow.locations T) l' -> l.1 != l'.1.
  { move=> hl'.
    apply/negP => /eqP he.
    move/negP: hs; apply.
    rewrite he.
    exact: fhas_in hl'. }
  split.
  + apply: shadow_inv_put => //; apply: hnot; rewrite /smud_shadow.locations;
      fmap_solve.
  + apply: numeric_put => //; apply: hnot; rewrite /smud_shadow.locations;
      fmap_solve.
- move=> o ho x.
  exact: numeric_oracle.
Qed.

End Numeric.
