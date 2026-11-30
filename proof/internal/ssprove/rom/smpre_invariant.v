(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_invariant

    The ideal transcript preserves the SM-UD invariant and the static
    class of cached targets. Both hidden and image hits are monotone. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smud_shadow smud_shadow_state smud_shadow_coupling
  smud_shadow_invariant smpre smpre_cached smpre_shadow smpre_state
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smud smpre smud_rom smud_shadow smpre_rom smpre_cached smpre_shadow.
#[local] Open Scope package_scope.

Section Invariant.
Context (T : thf) (C : th_T T -> bool).

Lemma smpre_base_targets {A : choiceType} (c : raw_code A)
    (vc : ValidCode (smud_shadow.locations T) [interface] c) :
  completed_preserves (smpre_targets_valid T C) c.
Proof.
apply: smpre_preserves_frame vc _.
move=> l v hl h ht.
apply: smpre_targets_put => //.
by fmap_invert hl.
Qed.

Lemma smpre_base_target_map {A : choiceType} (c : raw_code A)
    (vc : ValidCode (smud_shadow.locations T) [interface] c) h out :
  out \in dinsupp (completed_run c h) ->
  get_heap out.2 (targets_loc T) = get_heap h (targets_loc T).
Proof.
have hp : completed_preserves
    (fun s => get_heap s (targets_loc T) = get_heap h (targets_loc T)) c.
{ apply: smpre_preserves_frame vc _.
  move=> l v hl s hs.
  fmap_invert hl; by rewrite get_set_heap_neq. }
exact: (hp h erefl out).
Qed.

Lemma smpre_base_flag {A : choiceType} (c : raw_code A)
    (vc : ValidCode (smud_shadow.locations T) [interface] c) :
  completed_preserves (fun h => is_true (get_heap h image_loc)) c.
Proof.
apply: smpre_preserves_frame vc _.
move=> l v hl h hf.
fmap_invert hl; by rewrite get_set_heap_neq.
Qed.

Lemma smpre_base_bad {A : choiceType} (c : raw_code A)
    (vc : ValidCode (smud_shadow.locations T) [interface] c) :
  completed_preserves (fun h => is_true (smud_shadow.bad T h)) c ->
  completed_preserves (fun h => is_true (bad T h)) c.
Proof.
move=> hm h /orP [hb|hf] out ho.
- apply/orP; left. exact: (hm h hb out ho).
- apply/orP; right. exact: (smpre_base_flag c vc h hf out ho).
Qed.

#[local] Instance smpre_base_seed_valid (I : Interface) :
  ValidCode (smud_shadow.locations T) I (get_pp T).
Proof. rewrite /get_pp /smud_shadow.locations; ssprove_valid. Qed.

Lemma smpre_seed_inv : completed_preserves (smpre_inv T C) (get_pp T).
Proof.
move=> h [hi ht] out ho; split.
- exact: (shadow_get_pp_inv T C h hi out ho).
- exact: (smpre_base_targets _ (smpre_base_seed_valid _) h ht out ho).
Qed.

Lemma smpre_seed_bad : completed_preserves (fun h => is_true (bad T h)) (get_pp T).
Proof.
apply: smpre_base_bad (smpre_base_seed_valid _) _.
exact: shadow_get_pp_bad.
Qed.

Lemma smpre_child_query_inv p t :
  completed_preserves (smpre_inv T C) (smud_shadow.query_body T C p false t).
Proof.
move=> h [hi ht] out ho; split.
- exact: (shadow_query_inv T C p t h hi out ho).
- exact: (smpre_base_targets _ (smud_shadow.query_body_valid T C p _ _ _) h ht out ho).
Qed.

Lemma smpre_child_query_bad p b t :
  completed_preserves (fun h => is_true (bad T h)) (smud_shadow.query_body T C p b t).
Proof.
apply: smpre_base_bad (smud_shadow.query_body_valid T C p _ _ _) _.
exact: shadow_query_bad.
Qed.

Lemma smpre_child_hash_inv q x :
  completed_preserves (smpre_inv T C) (smud_shadow.hash_body T C q x).
Proof.
move=> h [hi ht] out ho; split.
- exact: (shadow_hash_inv T C q x h hi out ho).
- exact: (smpre_base_targets _ (smud_shadow.hash_body_valid T C q _ _) h ht out ho).
Qed.

Lemma smpre_child_hash_bad q x :
  completed_preserves (fun h => is_true (bad T h)) (smud_shadow.hash_body T C q x).
Proof.
apply: smpre_base_bad (smud_shadow.hash_body_valid T C q _ _) _.
exact: shadow_hash_bad.
Qed.

Lemma smpre_record_bad x y :
  completed_preserves (fun s => is_true (bad T s)) (record T C x y).
Proof.
move=> h hb out; rewrite smpre_record_run => /in_dunit -> /=.
exact: smpre_bad_record.
Qed.

Lemma smpre_cache_bad j t y :
  completed_preserves (fun s => is_true (bad T s)) (smpre_cache T j t y).
Proof.
move=> h hb out; rewrite smpre_cache_run => /in_dunit -> /=.
exact: smpre_bad_cache.
Qed.

Lemma smpre_query_inv p t :
  completed_preserves (smpre_inv T C) (query_body T C p false t).
Proof.
move=> h hi out.
rewrite /query_body.
cbn [bind completed_run].
case hc: (C t); last first.
{ rewrite /smud_shadow.query_body hc assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
apply: (completed_preserves_bind _ _ _ (smpre_child_query_inv p t) _ h hi out).
move=> y h' hi' out'.
rewrite smpre_cache_run => /in_dunit -> /=.
exact: smpre_inv_cache.
Qed.

Lemma smpre_hash_inv q x :
  completed_preserves (smpre_inv T C) (hash_body T C q x).
Proof.
apply: completed_preserves_bind (smpre_child_hash_inv q x) _.
move=> y h hi out.
rewrite smpre_record_run => /in_dunit -> /=.
exact: smpre_inv_record.
Qed.

Lemma smpre_query_bad p a t :
  completed_preserves (fun h => is_true (bad T h)) (query_body T C p a t).
Proof.
move=> h hb out.
rewrite /query_body.
cbn [bind completed_run].
apply: (completed_preserves_bind _ _ _ (smpre_child_query_bad p a t) _ h hb out).
move=> y; exact: smpre_cache_bad.
Qed.

Lemma smpre_hash_bad q x :
  completed_preserves (fun h => is_true (bad T h)) (hash_body T C q x).
Proof.
apply: completed_preserves_bind (smpre_child_hash_bad q x) _.
move=> y; exact: smpre_record_bad.
Qed.

Lemma smpre_check_inv q b j m :
  completed_preserves (smpre_inv T C) (check_body T C q b j m).
Proof.
move=> h hi out.
rewrite /check_body.
cbn [bind completed_run].
rewrite completed_assert.
case: (get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [bind completed_run].
case: (getm _ j) => [[t y]|]; last by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ smpre_seed_inv _ h hi out).
move=> pp.
apply: completed_preserves_bind (smpre_hash_inv q ((pp, t), m)) _.
by move=> z s hs out' /= /in_dunit ->.
Qed.

Lemma smpre_check_bad q b j m :
  completed_preserves (fun h => is_true (bad T h)) (check_body T C q b j m).
Proof.
move=> h hb out.
rewrite /check_body.
cbn [bind completed_run].
rewrite completed_assert.
case: (get_heap h ud_rev_loc); last by move=> /in_dunit ->.
cbn [bind completed_run].
case: (getm _ j) => [[t y]|]; last by move=> /in_dunit ->.
apply: (completed_preserves_bind _ _ _ smpre_seed_bad _ h hb out).
move=> pp.
apply: completed_preserves_bind (smpre_hash_bad q ((pp, t), m)) _.
by move=> z s hs out' /= /in_dunit ->.
Qed.

Lemma smpre_reveal_inv : completed_preserves (smpre_inv T C)
    (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind smpre_seed_inv _.
move=> pp h hi out /= /in_dunit -> /=.
exact: smpre_inv_put hi.
Qed.

Lemma smpre_reveal_bad : completed_preserves (fun h => is_true (bad T h))
    (pp ← get_pp T ;; #put ud_rev_loc := true ;; ret pp).
Proof.
apply: completed_preserves_bind smpre_seed_bad _.
move=> pp h hb out /= /in_dunit -> /=.
by rewrite smpre_bad_put.
Qed.

Lemma smpre_base_eval_valid t m : ValidCode (smud_shadow.locations T) [interface]
    (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)).
Proof.
rewrite /get_pp /read_hash /rom_read /smud_shadow.locations /map_loc.
ssprove_valid.
Qed.

Lemma smpre_eval_inv t m : completed_preserves (smpre_inv T C)
    (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)).
Proof.
move=> h [hi ht] out ho; split.
- exact: (shadow_eval_inv T C t m h hi out ho).
- exact: (smpre_base_targets _ (smpre_base_eval_valid t m) h ht out ho).
Qed.

Lemma smpre_eval_bad t m : completed_preserves (fun h => is_true (bad T h))
    (#assert ~~ C t ;; pp ← get_pp T ;; read_hash T ((pp, t), m)).
Proof.
exact: (smpre_base_bad _ (smpre_base_eval_valid t m) (shadow_eval_bad T C t m)).
Qed.

Lemma smpre_ideal_inv p q (o : opsig) (x : src o) :
  fhas (I_SMPRE_rom T) o ->
  completed_preserves (smpre_inv T C) (resolve (smpre_shadow_game T C p q false false) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve. exact: smpre_query_inv.
- case: x.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE. exact: smpre_reveal_inv.
- case: x => j m.
  rewrite check_resolve. exact: smpre_check_inv.
- case: x => t m.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE. exact: smpre_eval_inv.
- rewrite hash_resolve. exact: smpre_hash_inv.
Qed.

Lemma smpre_oracle_bad p q a b (o : opsig) (x : src o) :
  fhas (I_SMPRE_rom T) o ->
  completed_preserves (fun h => is_true (bad T h))
    (resolve (smpre_shadow_game T C p q a b) o x).
Proof.
move=> ho; fmap_invert ho.
- rewrite query_resolve. exact: smpre_query_bad.
- case: x.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE. exact: smpre_reveal_bad.
- case: x => j m.
  rewrite check_resolve. exact: smpre_check_bad.
- case: x => t m.
  rewrite /smpre_shadow_game /resolve /= coerce_kleisliE. exact: smpre_eval_bad.
- rewrite hash_resolve. exact: smpre_hash_bad.
Qed.

End Invariant.
