(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.guard.shadow

    Both proof modes preserve the public zero-budget behavior. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow smtcr_shadow.
From Shrincs.internal.ssprove.suf.grind Require Import shadow.

Import PackageNotation stcrp_option_rom grind_shadow strong_shadow.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (Mb : choice_type)
  (decode : smtcr_shadow.row_input T -> option (th_T T * smtcr_shadow.row_input T))
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat) (real : bool).

Lemma shadow_grind_strong_query_zero_budget q (t : th_T T) (m : Mb) answer :
  AdvOf (shadow_game T Mb decode C anchor enc prp cap 0 q real)
    (guard_calls (stcrp_option.SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      (t, m) 1 answer) = 0%R.
Proof.
apply: guard_adv_eq; simplify_linking.
rewrite /query_body.
by case: (C t).
Qed.

Lemma shadow_grind_strong_hash_zero_budget p (x : hash_input T) answer :
  AdvOf (shadow_game T Mb decode C anchor enc prp cap p 0 real)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq; simplify_linking.
by rewrite /hash_body /rom_charge !Pr_code_get /=.
Qed.

End Guards.
