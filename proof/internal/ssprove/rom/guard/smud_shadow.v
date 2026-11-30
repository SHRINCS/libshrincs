(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.smud_shadow

    The instrumentation keeps challenge and HASH exhaustion checks
    independent of the experiment bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle smud smud_shadow.

Import PackageNotation smud smud_rom smud_shadow.
#[local] Open Scope package_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool).

Lemma shadow_query_zero_budget q (t : th_T T) (answer : bool) :
  AdvOf (shadow_game T C 0 q)
    (guard_calls (UQUERY, (th_T T, th_N T)) t 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
rewrite /query_body.
by case: (C t).
Qed.

Lemma shadow_hash_zero_budget p (x : hash_input T) (answer : bool) :
  AdvOf (shadow_game T C p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite /hash_body /rom_charge !Pr_code_get /=.
Qed.

End Guards.
