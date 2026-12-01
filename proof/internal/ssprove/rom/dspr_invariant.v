(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_invariant

    The game enforces the slice and target invariants against every valid
    prefix adversary, including adaptive queries and aborting programs. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle dspr dspr_state smud_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation dspr_rom GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Invariant.
Context (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool)
  (p q N : nat) (enc : 'I_N -> th_N T)
  (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).
Let P := dspr_state T encode C N enc.

Lemma dspr_query_preserves b t x :
  preserves_state P (resolve (DSPR_rom T encode C p q b)
    (dspr.DQUERY, (th_T T × dspr.node, th_N T)) (t,x)).
Proof.
move=> h hh out.
rewrite /DSPR_rom /resolve /= coerce_kleisliE Pr_code_get.
case: (get_heap h dspr.done_loc) => /=; first
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
case hc: (C t) => /=; last
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite Pr_code_get.
case: (get_heap h dspr.revealed_loc) => /=; first
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite Pr_code_get.
case: (size (get_heap h (dspr.tweaks_loc T)) < p)%nat => /=; last
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
case ht: (t \notin get_heap h (dspr.tweaks_loc T)) => /=; last
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite Pr_code_get !Pr_code_put.
change (out \in dinsupp (Pr_code (pp ← dspr.get_pp T ;; read_hash T ((pp,t),encode x))
  (dspr_record T h t x)) -> P out.2).
rewrite Pr_code_bind => /dinsupp_dlet [[pp h'] hs hr].
apply: (dspr_query_finish T encode C N enc hu h t x (pp,h') out hh hc ht hs).
by rewrite in_dinsupp.
Qed.

Lemma dspr_reveal_preserves b :
  preserves_state P (resolve (DSPR_rom T encode C p q b)
    (dspr.DGETPP, ('unit, th_PP T)) tt).
Proof.
move=> h hh out.
rewrite /DSPR_rom /resolve /= coerce_kleisliE Pr_code_get.
case: (get_heap h dspr.done_loc) => /=; first
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
change (out \in dinsupp (Pr_code (pp ← dspr.get_pp T ;;
  #put dspr.revealed_loc := true ;; ret pp) h) -> P out.2).
rewrite Pr_code_bind => /dinsupp_dlet [[pp h'] hs ho].
have hh' := dspr_seed_state T encode C N enc h hh (pp,h') hs.
move: ho; rewrite -in_dinsupp Pr_code_put Pr_code_ret => /in_dunit -> /=.
apply: dspr_state_put hh' => //.
Qed.

Lemma dspr_eval_preserves b t m :
  preserves_state P (resolve (DSPR_rom T encode C p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t,m)).
Proof.
move=> h hh out.
rewrite /DSPR_rom /resolve /= coerce_kleisliE Pr_code_get.
case: (get_heap h dspr.done_loc) => /=; first
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
case hc: (C t) => /=; first
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
change (out \in dinsupp (Pr_code (pp ← dspr.get_pp T ;;
  read_hash T ((pp,t),m)) h) -> P out.2).
rewrite Pr_code_bind => /dinsupp_dlet [[pp h'] hs ho].
have hh' := dspr_seed_state T encode C N enc h hh (pp,h') hs.
have hr : out \in dinsupp (Pr_code (read_hash T ((pp,t),m)) h')
  by rewrite in_dinsupp.
apply: (dspr_state_read T encode C N enc h' ((pp,t),m) out hh').
- apply: (dspr_read_support T N enc hu h' ((pp,t),m) out _ hr).
  exact: dspr_state_images hh'.
- move=> pp' t' ht'.
  have he : (pp,t) != (pp',t').
  { apply/negP => /eqP he; case: he => _ he.
    by subst t'; rewrite hc in ht'. }
  rewrite (negbTE he) add0n.
  exact: dspr_state_load _ _ _ _ _ _ hh' pp' t' ht'.
Qed.

Lemma dspr_hash_preserves b z :
  preserves_state P (resolve (DSPR_rom T encode C p q b)
    (HASH, (hash_input T, th_N T)) z).
Proof.
move=> h hh out.
rewrite /DSPR_rom /resolve /= coerce_kleisliE Pr_code_get.
case: (get_heap h dspr.done_loc) => /=; first
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite /charge /rom_charge Pr_code_get.
case: (get_heap h count_loc < q)%nat => /=; last
  by rewrite Pr_code_sample dlet_null_ext in_dinsupp dnullE eqxx.
rewrite Pr_code_put => ho.
pose h' := set_heap h count_loc (get_heap h count_loc).+1.
have hh' : P h'.
{ case: hh => hl hi hk; split.
  - move=> pp t ht; rewrite /h' get_set_heap_eq !get_set_heap_neq // addSn.
    exact: leq_trans (hl pp t ht) (leqnSn _).
  - by rewrite /h' get_set_heap_neq.
  - by rewrite /h' !get_set_heap_neq.
}
apply: (dspr_state_read T encode C N enc h' z out hh').
- apply: (dspr_read_support T N enc hu h' z out _ ho).
  exact: dspr_state_images hh'.
- move=> pp t ht; rewrite /h' get_set_heap_eq !get_set_heap_neq // addSn.
  apply: leq_trans (leq_add (leq_b1 _) (dspr_state_load _ _ _ _ _ _ hh pp t ht)) _.
  by rewrite add1n.
Qed.

Lemma dspr_prefix_preserves b (L : Locations)
    (sepL : fseparate L (locations T)) {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_DSPR_prefix T) c) :
  preserves_state P (code_link c (DSPR_rom T encode C p q b)).
Proof.
apply: preserves_state_link vc _ _.
- move=> l v hl h hh.
  have hn := notin_has_separate _ _ _ hl sepL.
  rewrite /locations /dspr.locations domm_union !in_fsetU !domm_mkfmap !inE /= !negb_or in hn.
  case/andP: hn => /and5P[hpp htg htw hrev hdone] /andP[hm hc].
  exact: dspr_state_put hm hc htw htg hpp hh.
- move=> o ho x.
  fmap_invert ho.
  + case: x => t m; exact: dspr_query_preserves.
  + case: x; exact: dspr_reveal_preserves.
  + case: x => t m; exact: dspr_eval_preserves.
  + exact: dspr_hash_preserves.
Qed.

End Invariant.
