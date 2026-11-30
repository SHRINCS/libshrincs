(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_image_bound

    The image-hit probability is at most q/N for every adversary,
    including arbitrary aborts and target/query interleavings. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_invariant smud_bound completion completed_invariant
  smpre smpre_cached smpre_shadow smpre_state smpre_adaptive smpre_image_state
  smpre_image_potential smpre_image_rule smpre_image_hash smpre_image_query.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached smpre_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Bound.
Context (T : thf) (C : th_T T -> bool) (q N : nat).
Local Abbreviation pot := (image_potential T q N).
Local Abbreviation inv := (smpre_image_inv T C q).

Lemma image_rule_irrelevant {A : choiceType} (l : Location) (v : l) (c : raw_code A) :
  l.1 != (ud_tws_loc T).1 -> l.1 != (targets_loc T).1 ->
  l.1 != (map_loc T).1 -> l.1 != (outputs_loc T).1 ->
  l.1 != image_loc.1 -> l.1 != count_loc.1 ->
  image_rule T C q N c -> image_rule T C q N (putr l v c).
Proof.
move=> ht hg hm ho hb hc hr.
apply: image_rule_put hr.
- move=> h hi; exact: image_inv_put hi.
- by move=> h; rewrite get_set_heap_neq // eq_sym.
- move=> h; by rewrite image_potential_put.
Qed.

Lemma image_seed_rule : image_rule T C q N (get_pp T).
Proof.
rewrite /get_pp; apply: image_rule_get => -[pp|].
- exact: image_rule_ret.
- apply: image_rule_bind; first exact: image_rule_dist.
  move=> pp; apply: image_rule_irrelevant => //.
  exact: image_rule_ret.
Qed.

Lemma image_eval_read_rule (hN : LosslessCode (th_dN T)) x :
  ~~ C x.1.2 -> image_rule T C q N (read_hash T x).
Proof.
move=> hc h hi hf F hF; rewrite /read_hash /rom_read.
cbn [completed_run].
case: (getm (get_heap h (map_loc T)) x) => [y|].
- rewrite /= dlet_unit_ext; exact: hF (Some y, h) hi hf.
- rewrite completed_dist_bind // dlet_dlet_ext.
  apply: dlet_support_le; first exact: image_potential_ge0.
  move=> y hy; rewrite /= dlet_unit_ext.
  rewrite -(image_potential_put T q N h (map_loc T)
    (setm (get_heap h (map_loc T)) x y)) //.
  apply: hF.
  + apply: image_inv_map hi _; by rewrite (negbTE hc).
  + by rewrite get_set_heap_neq.
Qed.

Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T))
  (hPP : LosslessCode (th_dPP T)) (hpos : (0 < N)%nat)
  (enc : 'I_N -> th_N T) (henc : injective enc)
  (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).

Lemma image_check_rule b j m : image_rule T C q N (check_body T C q b j m).
Proof.
rewrite /check_body; apply: image_rule_get => revealed.
apply: image_rule_assert; apply: image_rule_get => tgts.
case: (getm tgts j) => [[t y]|]; last exact: image_rule_ret.
eapply image_rule_bind with (c := get_pp T); first exact: image_seed_rule.
move=> pp; apply: image_rule_bind.
- exact: (image_hash_rule T C q N hN hpos enc henc hu).
- move=> z; exact: image_rule_ret.
Qed.

Lemma image_oracle_rule p (o : opsig) (x : src o) :
  fhas (I_SMPRE_rom T) o ->
  image_rule T C q N (resolve (smpre_shadow_game T C p q false false) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve; exact: (image_query_rule T C q N hM hN hPP hpos enc henc hu).
- case: x.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  eapply image_rule_bind with (c := get_pp T); first exact: image_seed_rule.
  move=> pp; apply: image_rule_irrelevant => //; exact: image_rule_ret.
- case: x => j m; rewrite check_resolve; exact: image_check_rule.
- case: x => t m.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  move=> h hi hf F hF; rewrite completed_assert.
  case hc: (~~ C t); last by rewrite dlet_unit_ext; exact: hF (None, h) hi hf.
  have he : image_rule T C q N (pp ← get_pp T ;; read_hash T ((pp, t), m)).
  { eapply image_rule_bind with (c := get_pp T); first exact: image_seed_rule.
    move=> pp; exact: (image_eval_read_rule hN ((pp, t), m) hc). }
  exact: he h hi hf F hF.
- rewrite hash_resolve; exact: (image_hash_rule T C q N hN hpos enc henc hu).
Qed.

Lemma image_adaptive_rule p (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) :
  image_rule T C q N (code_link c (smpre_shadow_game T C p q false false)).
Proof.
induction vc as [a | o x k Ho Hk IH | l k Hl Hk IH |
  l v k Hl Hk IH | op k Hk IH]; cbn [code_link].
- exact: image_rule_ret.
- apply: image_rule_bind IH; exact: image_oracle_rule.
- exact: image_rule_get IH.
- apply: image_rule_irrelevant IH;
    apply: (smpre_adversary_location T L sepL l _ Hl);
    rewrite /smpre_shadow.locations; fmap_solve.
- exact: image_rule_sample IH.
Qed.

Lemma image_initial pp : inv (shadow_initial T pp).
Proof.
rewrite /smpre_image_inv /image_reserved /image_unique /image_table /image_clean.
rewrite /shadow_initial get_set_heap_eq !get_set_heap_neq //.
Qed.

Lemma smpre_image_bad_le p (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) pp :
  \P_[completed_run (code_link c (smpre_shadow_game T C p q false false)) (shadow_initial T pp)]
    (bad_pair (fun h => get_heap h image_loc)) <= q%:R / N%:R.
Proof.
set mu := completed_run _ _.
have he : \P_[mu] (bad_pair (fun h => get_heap h image_loc)) =
    dmargin (fun out => get_heap out.2 image_loc) mu true.
{ rewrite pr_pred1 pr_dmargin; apply: eq_pr => out.
  change (get_heap out.2 image_loc = (get_heap out.2 image_loc == true)).
  by case: (get_heap out.2 image_loc). }
rewrite he dmarginE /mu.
have hf : get_heap (shadow_initial T pp) image_loc = false.
{ by rewrite /shadow_initial !get_set_heap_neq. }
have hp : pot (shadow_initial T pp) = q%:R / N%:R.
{ rewrite /image_potential initial_count /shadow_initial !get_set_heap_neq //.
  by rewrite /image_pending /= subn0 addn0. }
rewrite -hp.
apply: (image_adaptive_rule p L sepL c vc _ (image_initial pp) hf).
move=> out hi hout; rewrite dunit1E hout /=.
exact: image_potential_ge0.
Qed.

End Bound.
