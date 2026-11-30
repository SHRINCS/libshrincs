(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.smpre_cached

    Protocol guards for the random-oracle SM-PRE game and its proof
    instrumentation. Every refusal is independent of the CHECK bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud smpre smpre_cached smpre_shadow.

Import PackageNotation smud smpre smud_rom smpre_rom smpre_cached.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool).

Lemma smpre_cached_query_class_abort b p q t h : ~~ C t ->
  Pr_code (resolve (SMPRE_cached T C p q b) (PQUERY, (th_T T, th_N T)) t) h =
  Pr_code fail h.
Proof.
move=> hc; simplify_linking.
by rewrite (negbTE hc).
Qed.

Lemma smpre_cached_query_phase_abort b p q t h : get_heap h ud_rev_loc = true ->
  Pr_code (resolve (SMPRE_cached T C p q b) (PQUERY, (th_T T, th_N T)) t) h =
  Pr_code fail h.
Proof.
move=> hr; simplify_linking.
case: (C t) => //=.
by rewrite Pr_code_get hr /=.
Qed.

Lemma smpre_cached_query_budget_abort b p q t h :
  get_heap h ud_rev_loc = false -> (p <= size (get_heap h (ud_tws_loc T)))%nat ->
  Pr_code (resolve (SMPRE_cached T C p q b) (PQUERY, (th_T T, th_N T)) t) h =
  Pr_code fail h.
Proof.
move=> hr hc; simplify_linking.
case: (C t) => //=.
by rewrite Pr_code_get hr /= Pr_code_get ltnNge hc /=.
Qed.

Lemma smpre_cached_query_duplicate_abort b p q t h :
  get_heap h ud_rev_loc = false -> t \in get_heap h (ud_tws_loc T) ->
  Pr_code (resolve (SMPRE_cached T C p q b) (PQUERY, (th_T T, th_N T)) t) h =
  Pr_code fail h.
Proof.
move=> hr ht; simplify_linking.
case: (C t) => //=.
rewrite Pr_code_get hr /= Pr_code_get ht /=.
by case: (_ < p)%nat.
Qed.

Lemma smpre_cached_check_phase_abort b p q j m h : get_heap h ud_rev_loc = false ->
  Pr_code (resolve (SMPRE_cached T C p q b) (PCHECK, ('nat × th_M T, 'bool)) (j, m)) h =
  Pr_code fail h.
Proof.
move=> hr; simplify_linking.
by rewrite Pr_code_get hr /=.
Qed.

Lemma smpre_cached_check_missing_target b p q j m h :
  get_heap h ud_rev_loc = true -> getm (get_heap h (targets_loc T)) j = None ->
  Pr_code (resolve (SMPRE_cached T C p q b) (PCHECK, ('nat × th_M T, 'bool)) (j, m)) h =
  Pr_code (ret false) h.
Proof.
move=> hr hj; simplify_linking.
by rewrite Pr_code_get hr /= Pr_code_get hj /=.
Qed.

Lemma smpre_cached_check_budget_abort b p q j m h pp t y :
  get_heap h ud_rev_loc = true -> get_heap h (ud_pp_loc T) = Some pp ->
  getm (get_heap h (targets_loc T)) j = Some (t, y) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (SMPRE_cached T C p q b) (PCHECK, ('nat × th_M T, 'bool)) (j, m)) h =
  Pr_code fail h.
Proof.
move=> hr hp hj hc; simplify_linking.
rewrite Pr_code_get hr /= Pr_code_get hj /= /get_pp Pr_code_get hp /=.
rewrite /rom_charge Pr_code_get ltnNge hc /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma smpre_cached_eval_class_abort b p q t m h : C t ->
  Pr_code (resolve (SMPRE_cached T C p q b) (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h =
  Pr_code fail h.
Proof.
move=> hc; simplify_linking.
by rewrite hc /=.
Qed.

Lemma smpre_cached_hash_budget_abort b p q x h : (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (SMPRE_cached T C p q b) (smpre_rom.HASH, (hash_input T, th_N T)) x) h =
  Pr_code fail h.
Proof.
move=> hc; simplify_linking.
rewrite /rom_charge Pr_code_get ltnNge hc /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma smpre_cached_hash_bit_independent p q n x answer :
  AdvOf (SMPRE_cached T C p q)
    (guard_calls (smpre_rom.HASH, (hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq; simplify_linking.
reflexivity.
Qed.

Lemma smpre_shadow_hash_bit_independent p q a n x answer :
  AdvOf (smpre_shadow.smpre_shadow_game T C p q a)
    (guard_calls (smpre_rom.HASH, (hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq; simplify_linking.
reflexivity.
Qed.

End Guards.
