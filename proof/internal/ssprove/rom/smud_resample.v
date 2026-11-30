(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smud_resample

    Resample the hidden input of each ideal challenge while retaining its
    public parameter, tweak and returned output. This kernel exposes the
    independence needed to apply the fixed-transcript hidden-point bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability fill_exchange fill_avoid.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smud smud_shadow smud_shadow_state hidden_point completion completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smud_rom smud_shadow GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Resample.
Context (T : thf).

Definition replace_input (pl : plant T) (x : th_M T) : plant T :=
  ((pl.1.1, x), pl.2).

Fixpoint redraw (ps : seq (plant T)) : {distr (seq (plant T)) / Axioms.R} :=
  match ps with
  | [::] => dunit [::]
  | pl :: ps' =>
      \dlet_(x <- Pr_fst (th_dM T))
        dmargin (fun rest => replace_input pl x :: rest) (redraw ps')
  end.

Definition redraw_heap (h : heap) : {distr heap / Axioms.R} :=
  dmargin (fun ps => set_heap h (plants_loc T) ps)
    (redraw (get_heap h (plants_loc T))).

Lemma redraw_get h (l : Location) : l.1 != (plants_loc T).1 ->
  forall s, s \in dinsupp (redraw_heap h) -> get_heap s l = get_heap h l.
Proof.
move=> hl s.
rewrite /redraw_heap dmarginE => /dinsupp_dlet [ps hp hs].
move: hs; rewrite -in_dinsupp => /in_dunit ->.
by rewrite get_set_heap_neq // eq_sym.
Qed.

Lemma redraw_put h (l : Location) (v : l) : l.1 != (plants_loc T).1 ->
  redraw_heap (set_heap h l v) =
  dmargin (fun s => set_heap s l v) (redraw_heap h).
Proof.
move=> hl.
rewrite /redraw_heap get_set_heap_neq //; try by rewrite eq_sym.
rewrite [RHS]dmarginE dlet_dmargin_ext [LHS]dmarginE.
apply: eq_dlet => ps.
congr (dunit _).
apply: set_heap_commut.
exact: hl.
Qed.

Lemma redraw_frame (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 != (plants_loc T).1)
    {A : choiceType} (c : raw_code A) (vc : ValidCode L [interface] c) h :
  (\dlet_(s <- redraw_heap h) completed_run c s) =
  lift_heap redraw_heap (completed_run c h).
Proof.
eapply completed_kernel_frame with (L := L) (K := redraw_heap) (h := h).
- move=> s l hl.
  apply: redraw_get.
  exact: hloc.
- move=> s l v hl.
  apply: redraw_put.
  exact: hloc.
- exact: vc.
Qed.

Lemma redraw_original C p q b (o : opsig) (x : src o) h :
  fhas (I_SMUD_rom T) o ->
  (\dlet_(s <- redraw_heap h) completed_run (resolve (SMUD_rom T C p q b) o x) s) =
  lift_heap redraw_heap (completed_run (resolve (SMUD_rom T C p q b) o x) h).
Proof.
move=> ho.
eapply redraw_frame with (L := smud_rom.locations T).
- move=> l hl.
  fmap_invert hl; by [].
- exact: (valid_resolve _ _ _ _ o x (pack_valid (SMUD_rom T C p q b)) ho).
Qed.

Lemma redraw_cons h pl :
  redraw_heap (set_heap h (plants_loc T) (pl :: get_heap h (plants_loc T))) =
  \dlet_(x <- Pr_fst (th_dM T))
    \dlet_(ps <- redraw (get_heap h (plants_loc T)))
      dunit (set_heap h (plants_loc T) (replace_input pl x :: ps)).
Proof.
rewrite /redraw_heap get_set_heap_eq /= dmargin_dlet_ext.
apply: eq_dlet => x.
rewrite dmarginE dlet_dmargin_ext.
apply: eq_dlet => ps.
by rewrite set_heap_contract.
Qed.

Lemma redraw_empty h :
  redraw_heap (set_heap h (plants_loc T) [::]) =
  dunit (set_heap h (plants_loc T) [::]).
Proof.
by rewrite /redraw_heap get_set_heap_eq /= dmarginE dlet_unit_ext set_heap_contract.
Qed.

Definition plant_bad (qs : seq (th_T T × th_M T)) (ps : seq (plant T)) : bool :=
  has (fun pl => plant_input T pl \in qs) ps.

Lemma bad_plant_bad h :
  bad T h = plant_bad (get_heap h (queries_loc T)) (get_heap h (plants_loc T)).
Proof. by rewrite /bad has_sym has_map. Qed.

Lemma redraw_bad h :
  \P_[redraw_heap h] (bad T) =
  \P_[redraw (get_heap h (plants_loc T))]
    (plant_bad (get_heap h (queries_loc T))).
Proof.
rewrite /redraw_heap pr_dmargin.
apply: eq_pr => ps.
change (bad T (set_heap h (plants_loc T) ps) =
  plant_bad (get_heap h (queries_loc T)) ps).
by rewrite bad_plant_bad get_set_heap_eq get_set_heap_neq.
Qed.

Lemma query_slice_pair (qs : seq (th_T T × th_M T)) t x :
  (x \in hidden_query_slice (th_T T) (th_M T) qs t) = ((t, x) \in qs).
Proof.
rewrite /hidden_query_slice in_fset.
apply/idP/idP.
- move=> /mapP [[k y] hky he].
  move: hky; rewrite mem_filter => /andP [hk hq].
  move/eqP: hk => /= hk.
  subst k.
  by rewrite he.
- move=> hq.
  apply/mapP.
  exists (t, x) => //.
  by rewrite mem_filter eqxx hq.
Qed.

Lemma redraw_miss qs pl x ps :
  x \notin hidden_query_slice (th_T T) (th_M T) qs pl.1.1.2 ->
  dmargin (plant_bad qs)
    (dmargin (fun rest => replace_input pl x :: rest) (redraw ps)) =
  dmargin (plant_bad qs) (redraw ps).
Proof.
move=> hx.
rewrite query_slice_pair in hx.
rewrite [LHS]dmarginE dlet_dmargin_ext [RHS]dmarginE.
apply: eq_dlet => rest.
congr (dunit _).
by rewrite /plant_bad /= /plant_input /replace_input /project_input /=
  (negbTE hx).
Qed.

Context (N : nat) (hN : (0 < N)%nat)
  (enc : 'I_N -> th_M T) (henc : injective enc)
  (huniform : Pr_fst (th_dM T) = dmargin enc (uniform N).π2).

Lemma redraw_bad_cost qs ps :
  dmargin (plant_bad qs) (redraw ps) true <=
  (hidden_cost (th_T T) (th_M T)
    (hidden_query_slice (th_T T) (th_M T) qs) [seq pl.1.1.2 | pl <- ps])%:R / N%:R.
Proof.
elim: ps => [|pl ps ih].
- by rewrite /= dmargin_dunit /plant_bad /= dunit1E /hidden_cost big_nil mul0r.
- rewrite /= dmargin_dlet_ext.
  pose c : Axioms.R := (hidden_cost (th_T T) (th_M T)
    (hidden_query_slice (th_T T) (th_M T) qs) [seq pl.1.1.2 | pl <- ps])%:R / N%:R.
  have hc : 0 <= c by rewrite /c divr_ge0 ?ler0n.
  have hg x : x \notin hidden_query_slice (th_T T) (th_M T) qs pl.1.1.2 ->
    `|dmargin (plant_bad qs)
       (dmargin (fun rest => replace_input pl x :: rest) (redraw ps)) true -
       dunit false true| <= c.
  { move=> hx.
    rewrite (redraw_miss qs pl x ps hx) dunit1E /= subr0.
    by rewrite ger0_norm ?ge0_mu. }
  have hb := finite_sample_split_le N hN (th_M T) (th_dM T) enc henc huniform
    (hidden_query_slice (th_T T) (th_M T) qs pl.1.1.2) c true
    (fun x => dmargin (plant_bad qs)
      (dmargin (fun rest => replace_input pl x :: rest) (redraw ps)))
    (fun _ => dunit false) hc hg.
  have hz : (\dlet_(_ <- Pr_fst (th_dM T)) dunit false) true = 0.
  { apply: dlet_at0 => x.
    by rewrite dunit1E. }
  rewrite hz subr0 in hb.
  apply: le_trans (ler_norm _) _.
  apply: le_trans hb _.
  by rewrite /c /hidden_cost big_cons natrD mulrDl.
Qed.

Lemma redraw_bad_le qs ps :
  uniq [seq pl.1.1.2 | pl <- ps] ->
  \P_[redraw ps] (plant_bad qs) <= (size qs)%:R / N%:R.
Proof.
move=> hu.
have he : dmargin (plant_bad qs) (redraw ps) true =
    \P_[redraw ps] (plant_bad qs).
{ rewrite pr_pred1 pr_dmargin.
  apply: eq_pr => ps'.
  change ((plant_bad qs ps' == true) = plant_bad qs ps').
  by case: (plant_bad qs ps'). }
rewrite -he.
apply: le_trans (redraw_bad_cost qs ps) _.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
exact: hidden_query_cost_le hu.
Qed.

End Resample.
