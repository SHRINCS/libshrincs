(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.smtcr_shadow

    The proof-only SM-TCR modes preserve phase and quota refusals. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smtcr smtcr_shadow.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool) (real : bool).

Lemma shadow_tcr_query_zero_budget q (t : th_T T) (m : th_M T) answer :
  AdvOf (shadow_game T C 0 q real)
    (guard_calls (TQUERY, (th_T T × th_M T, th_N T)) (t, m) 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
rewrite /query_body.
case: (C t) => //=.
Qed.

Lemma shadow_tcr_hash_zero_budget p (x : hash_input T) answer :
  AdvOf (shadow_game T C p 0 real)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite /hash_body /rom_charge !Pr_code_get /=.
Qed.

End Guards.
