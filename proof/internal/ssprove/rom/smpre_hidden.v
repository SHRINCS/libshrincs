(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_hidden

    The SM-UD hidden-input redraw and query-count argument extend to
    cached targets and charged CHECK calls. The resulting hidden-hit
    probability is q/M in the completed ideal SM-PRE execution. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_invariant
  smud_numeric smud_resample smud_deferral smud_bound smud_invariant
  smpre smpre_cached smpre_shadow smpre_state smpre_invariant smpre_adaptive
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smud_shadow smpre_rom smpre_cached smpre_shadow
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section Hidden.
Context (T : thf) (C : th_T T -> bool) (q : nat).

Lemma smpre_numeric_put h (l : Location) (v : l) :
  l.1 != (map_loc T).1 -> l.1 != (plants_loc T).1 ->
  l.1 != (queries_loc T).1 -> l.1 != (ud_tws_loc T).1 ->
  l.1 != count_loc.1 ->
  numeric_inv T C q h -> numeric_inv T C q (set_heap h l v).
Proof.
move=> hm hp hq ht hc [hi hn].
split; [exact: shadow_inv_put hi | exact: numeric_put hn].
Qed.

Lemma smpre_cache_numeric j t y :
  completed_preserves (numeric_inv T C q) (smpre_cache T j t y).
Proof.
move=> h hn out.
rewrite smpre_cache_run => /in_dunit -> /=.
apply: smpre_numeric_put => //.
exact: smpre_numeric_put hn.
Qed.

Lemma smpre_record_numeric x y :
  completed_preserves (numeric_inv T C q) (record T C x y).
Proof.
move=> h hn out.
rewrite smpre_record_run => /in_dunit -> /=.
rewrite /smpre_record_heap.
case: (C x.1.2) => //.
apply: smpre_numeric_put => //.
exact: smpre_numeric_put hn.
Qed.

Lemma smpre_seed_numeric : completed_preserves (numeric_inv T C q) (get_pp T).
Proof.
move=> h [hi hn] out ho; split.
- exact: (shadow_get_pp_inv T C h hi out ho).
- exact: (numeric_get_pp T q h hn out ho).
Qed.

Lemma smpre_query_numeric p t :
  completed_preserves (numeric_inv T C q) (query_body T C p false t).
Proof.
have hp : completed_preserves (numeric_inv T C q) (smud_shadow.query_body T C p false t).
{ move=> h [hi hn] out ho; split.
  - exact: (shadow_query_inv T C p t h hi out ho).
  - exact: (numeric_query T C q p t h (conj hi hn) out ho). }
move=> h hn out.
rewrite /query_body.
cbn [bind completed_run].
apply: (completed_preserves_bind _ _ _ hp _ h hn out).
move=> y; exact: smpre_cache_numeric.
Qed.

Lemma smpre_hash_numeric x :
  completed_preserves (numeric_inv T C q) (hash_body T C q x).
Proof.
have hp : completed_preserves (numeric_inv T C q) (smud_shadow.hash_body T C q x).
{ move=> h [hi hn] out ho; split.
  - exact: (shadow_hash_inv T C q x h hi out ho).
  - exact: (numeric_hash T C q x h hn out ho). }
apply: completed_preserves_bind hp _.
move=> y; exact: smpre_record_numeric.
Qed.

Lemma smpre_check_numeric b j m :
  completed_preserves (numeric_inv T C q) (check_body T C q b j m).
Proof.
move=> h hn out.
rewrite /check_body.
cbn [bind completed_run].
rewrite completed_assert.
case: (get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [bind completed_run].
case: (getm _ j) => [[t y]|]; last by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ smpre_seed_numeric _ h hn out).
move=> pp.
apply: completed_preserves_bind (smpre_hash_numeric ((pp, t), m)) _.
by move=> z s hs out' /= /in_dunit ->.
Qed.

Lemma smpre_numeric_oracle p (o : opsig) (x : src o) :
  fhas (I_SMPRE_rom T) o ->
  completed_preserves (numeric_inv T C q) (resolve (smpre_shadow_game T C p q false false) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve. exact: smpre_query_numeric.
- case: x.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  apply: completed_preserves_bind smpre_seed_numeric _.
  move=> pp h hn out /= /in_dunit -> /=.
  exact: smpre_numeric_put hn.
- case: x => j m.
  rewrite check_resolve. exact: smpre_check_numeric.
- case: x => t m.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  move=> h [hi hn] out ho; split.
  + exact: (shadow_eval_inv T C t m h hi out ho).
  + exact: (numeric_eval T C q t m h hn out ho).
- rewrite hash_resolve. exact: smpre_hash_numeric.
Qed.

Lemma smpre_numeric_adaptive p (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) :
  completed_preserves (numeric_inv T C q) (code_link c (smpre_shadow_game T C p q false false)).
Proof.
apply: completed_preserves_link vc _ _.
- move=> l v hl h hn.
  apply: smpre_numeric_put => //;
    apply: (smpre_adversary_location T L sepL l _ hl);
    rewrite /smpre_shadow.locations; fmap_solve.
- move=> o ho x; exact: smpre_numeric_oracle.
Qed.

Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T)).

Lemma smpre_redraw_cache j t y h :
  (\dlet_(s <- redraw_heap T h) completed_run (smpre_cache T j t y) s) =
  lift_heap (redraw_heap T) (completed_run (smpre_cache T j t y) h).
Proof.
eapply redraw_frame with (L := [fmap targets_loc T; outputs_loc T; image_loc]).
- move=> l hl; fmap_invert hl; by [].
- rewrite /smpre_cache /mark; ssprove_valid.
Qed.

Lemma smpre_redraw_record x y h :
  (\dlet_(s <- redraw_heap T h) completed_run (record T C x y) s) =
  lift_heap (redraw_heap T) (completed_run (record T C x y) h).
Proof.
eapply redraw_frame with (L := [fmap targets_loc T; outputs_loc T; image_loc]).
- move=> l hl; fmap_invert hl; by [].
- rewrite /record /mark; ssprove_valid.
Qed.

Lemma smpre_redraw_query p t h :
  (\dlet_(s <- redraw_heap T h) completed_run (query_body T C p false t) s) =
  lift_heap (redraw_heap T) (completed_run (query_body T C p false t) h).
Proof.
rewrite /query_body.
apply: completed_kernel_get; first by apply: redraw_get.
move=> tws s.
apply: completed_kernel_bind; first exact: redraw_query.
move=> y s'; exact: smpre_redraw_cache.
Qed.

Lemma smpre_redraw_hash x h :
  (\dlet_(s <- redraw_heap T h) completed_run (hash_body T C q x) s) =
  lift_heap (redraw_heap T) (completed_run (hash_body T C q x) h).
Proof.
rewrite /hash_body.
apply: completed_kernel_bind; first exact: redraw_hash.
move=> y s; exact: smpre_redraw_record.
Qed.

Lemma smpre_redraw_check b j m h :
  (\dlet_(s <- redraw_heap T h) completed_run (check_body T C q b j m) s) =
  lift_heap (redraw_heap T) (completed_run (check_body T C q b j m) h).
Proof.
rewrite /check_body.
apply: completed_kernel_get; first by apply: redraw_get.
move=> revealed s.
apply: completed_kernel_assert.
apply: completed_kernel_get; first by apply: redraw_get.
move=> tgts s'.
case: (getm tgts j) => [[t y0]|].
- apply: completed_kernel_bind.
  + eapply redraw_frame with (L := smud_rom.locations T).
    * move=> l hl; fmap_invert hl; by [].
    * exact: get_pp_valid.
  + move=> pp s''.
    apply: completed_kernel_bind; first exact: smpre_redraw_hash.
    move=> y s'''.
    by rewrite /= /lift_heap dlet_unit_ext dmarginE.
- by rewrite /= /lift_heap dlet_unit_ext dmarginE.
Qed.

Lemma smpre_redraw_oracle p (o : opsig) (x : src o) h :
  fhas (I_SMPRE_rom T) o ->
  (\dlet_(s <- redraw_heap T h)
    completed_run (resolve (smpre_shadow_game T C p q false false) o x) s) =
  lift_heap (redraw_heap T)
    (completed_run (resolve (smpre_shadow_game T C p q false false) o x) h).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve. exact: smpre_redraw_query.
- case: x.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  eapply redraw_frame with (L := smud_rom.locations T).
  + move=> l hl; fmap_invert hl; by [].
  + rewrite /get_pp /smud_rom.locations; ssprove_valid.
- case: x => j m.
  rewrite check_resolve. exact: smpre_redraw_check.
- case: x => t m.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE.
  eapply redraw_frame with (L := smud_rom.locations T).
  + move=> l hl; fmap_invert hl; by [].
  + rewrite /get_pp /read_hash /rom_read /smud_rom.locations /map_loc; ssprove_valid.
- rewrite hash_resolve. exact: smpre_redraw_hash.
Qed.

Lemma smpre_redraw_adaptive p (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) h :
  (\dlet_(s <- redraw_heap T h)
    completed_run (code_link c (smpre_shadow_game T C p q false false)) s) =
  lift_heap (redraw_heap T)
    (completed_run (code_link c (smpre_shadow_game T C p q false false)) h).
Proof.
eapply completed_kernel_link with (Inv := fun _ => True) (L := L)
  (I := I_SMPRE_rom T) (K := redraw_heap T).
- move=> s l hl.
  apply: redraw_get.
  apply: (smpre_adversary_location T L sepL l _ hl);
    rewrite /smpre_shadow.locations; fmap_solve.
- move=> s l v hl.
  apply: redraw_put.
  apply: (smpre_adversary_location T L sepL l _ hl);
    rewrite /smpre_shadow.locations; fmap_solve.
- by [].
- move=> o x ho s _; exact: smpre_redraw_oracle.
- by move=> o x ho s _ out hout.
- exact: vc.
- by [].
Qed.

Context (M : nat) (hpos : (0 < M)%nat)
  (enc : 'I_M -> th_M T) (henc : injective enc)
  (huniform : Pr_fst (th_dM T) = dmargin enc (uniform M).π2).

Lemma smpre_hidden_bad_le p (L : Locations)
    (sepL : fseparate L (smpre_shadow.locations T))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_SMPRE_rom T) c) pp :
  \P_[completed_run (code_link c (smpre_shadow_game T C p q false false)) (shadow_initial T pp)]
    (bad_pair (smud_shadow.bad T)) <= q%:R / M%:R.
Proof.
have hd := smpre_redraw_adaptive p L sepL c vc (shadow_initial T pp).
rewrite initial_redraw dlet_unit_ext in hd.
rewrite {1}hd lift_heap_bad.
apply: dlet_support_le; first by rewrite divr_ge0 ?ler0n.
move=> out hout.
have [_ [hu hcnt hq]] := smpre_numeric_adaptive p L sepL c vc
  (shadow_initial T pp) (initial_numeric T C q pp) out hout.
have he : dmargin (smud_shadow.bad T) (redraw_heap T out.2) true =
    \P_[redraw_heap T out.2] (smud_shadow.bad T).
{ rewrite pr_pred1 pr_dmargin.
  apply: eq_pr => s.
  change ((smud_shadow.bad T s == true) = smud_shadow.bad T s).
  by case: (smud_shadow.bad T s). }
rewrite he redraw_bad.
apply: le_trans (redraw_bad_le T M hpos enc henc huniform _ _ hu) _.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
exact: leq_trans hcnt hq.
Qed.

End Hidden.
