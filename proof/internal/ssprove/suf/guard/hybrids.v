(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.guard.hybrids

    The logged PRF games apply the bit only to the verdict. The stateful
    and stateless hybrids refuse terminal calls before setup regardless
    of the freshness test, leaf stage or acceptance predicate. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games leaf.opening
  leaf.known_message_game leaf.prepared.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  sampling.hop_resolve fors.cover ud.games ud.resolve ud.final ud.pre.
From Shrincs.internal.ssprove.suf Require Import prf_games sf_games sf_known
  sf_seed sf_prepared.
From Shrincs.internal.ssprove.suf.sl Require Import recheck filtered ud world
  cases ladder.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(* ------------------------------------------------------------------ *)
(** ** Logged PRF games *)

Lemma logged_keyed_forge_ignore accept hedged q_s q_h c answer :
  AdvOf (shrincs_logged_keyed accept hedged q_s q_h)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  by rewrite /shrincs_logged_keyed !shrincs_logged_forgeE
    /shrincs_logged_forge !bind_assoc.
Qed.

Lemma logged_sampledkey_forge_ignore accept hedged q_s q_h c answer :
  AdvOf (shrincs_logged_sampledkey accept hedged q_s q_h)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  by rewrite /shrincs_logged_sampledkey !shrincs_logged_forgeE
    /shrincs_logged_forge !bind_assoc.
Qed.

Lemma logged_post_prf_forge_ignore accept hedged q_s q_h route c answer :
  AdvOf (shrincs_logged_post_prf accept hedged q_s q_h route)
    (guard_calls (mkopsig path_rom.FORGE (shrincs_message × shrincs_signature)
      'bool) c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  by rewrite /shrincs_logged_post_prf !shrincs_logged_forgeE
    /shrincs_logged_forge !bind_assoc.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Stateful hybrids *)

Lemma sf_randomized_no_key P Q (fresh : bool -> sf_freshness) cm sg answer :
  AdvOf (fun b => sf_randomized P Q (fresh b))
    (guard_calls shrincs_fxmss_forge_op (cm, sg) 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  by rewrite /sf_randomized !sf_forgeE /sf_local_check /sf_check !Pr_code_get /=.
Qed.

Lemma sf_reprogrammed_no_key P Q (fresh : bool -> sf_freshness) cm sg answer :
  AdvOf (fun b => sf_reprogrammed P Q (fresh b))
    (guard_calls shrincs_fxmss_forge_op (cm, sg) 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  by rewrite /sf_reprogrammed !sf_forgeE /sf_local_check /sf_check !Pr_code_get /=.
Qed.

Lemma sf_preassigned_no_key P Q (filter : bool) (keep : bool -> sf_filter)
    (fresh : bool -> sf_freshness) cm sg answer :
  AdvOf (fun b => sf_preassigned P Q (fresh b) filter (keep b))
    (guard_calls shrincs_fxmss_forge_op (cm, sg) 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  by rewrite /sf_preassigned !sf_forgeE /sf_local_check /sf_check !Pr_code_get /=.
Qed.

Lemma sf_known_no_key (gate : bool -> sf_leaf_gate) q answer :
  AdvOf (fun b => sf_known (gate b))
    (guard_calls (known_message_check, (leaf_opening_opening, 'bool))
      q 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  rewrite !sf_known_checkE /sf_known_check.
  by rewrite !Pr_code_get /=.
Qed.

Lemma sf_seed_game_no_key (gate : bool -> sf_leaf_gate) q answer :
  AdvOf (fun b => sf_seed_game (gate b))
    (guard_calls (known_message_check, (leaf_opening_opening, 'bool))
      q 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  rewrite /sf_seed_game /resolve /= !coerce_kleisliE /sf_known_check.
  by rewrite !Pr_code_get /=.
Qed.

Lemma sf_prepared_no_key gate (stage : bool -> nat) q answer :
  AdvOf (fun b => sf_prepared gate (stage b))
    (guard_calls (known_message_check, (leaf_opening_opening, 'bool))
      q 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  rewrite !sf_prepared_checkE /sf_prepared_check.
  by rewrite !Pr_code_get /=.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Stateless hybrids *)

Lemma slh_filtered_with_no_key (allow : bool -> slh_freshness) hedged q_s K
    c answer :
  AdvOf (fun b => slh_filtered_with (allow b) hedged q_s K)
    (guard_calls slh_check_op c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  rewrite /slh_filtered_with !slh_recheck_check /slh_check_op !slh_check_resolve.
  rewrite /slh_recheck_body /slh_filtered_check !Pr_code_get !Pr_code_put
    !Pr_code_get !get_set_heap_neq //.
  by rewrite /= !Pr_code_sample !dlet_null_ext.
Qed.

Lemma slh_position_game_no_key (allow : bool -> slh_freshness) hedged q_s s V
    c answer :
  AdvOf (fun b => slh_position_game (allow b) hedged q_s s V)
    (guard_calls slh_check_op c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  rewrite /slh_position_game !slh_recheck_check /slh_check_op !slh_ud_game_check.
  rewrite /slh_recheck_body /slh_ud_check !Pr_code_get !Pr_code_put
    !Pr_code_get !get_set_heap_neq //.
  by rewrite /= !Pr_code_sample !dlet_null_ext.
Qed.

Lemma slh_world_game_no_key (allow : bool -> slh_freshness) hedged q_s bit V
    c answer :
  AdvOf (fun b => slh_world_game (allow b) hedged q_s bit V)
    (guard_calls slh_check_op c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  rewrite /slh_world_game !slh_recheck_check /slh_check_op !slh_p_game_check.
  rewrite /slh_recheck_body /slh_ud_check !Pr_code_get !Pr_code_put
    !Pr_code_get !get_set_heap_neq //.
  by rewrite /= !Pr_code_sample !dlet_null_ext.
Qed.

Lemma slh_key_game_no_key (allow : bool -> slh_freshness) hedged q_s K
    c answer :
  AdvOf (fun b => slh_key_game (allow b) hedged q_s K)
    (guard_calls slh_check_op c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  cbn [guard_repeat code_link].
  rewrite /slh_key_game !slh_recheck_check /slh_check_op !slh_pk_game_check.
  rewrite /slh_recheck_body /slh_filtered_check !Pr_code_get !Pr_code_put
    !Pr_code_get !get_set_heap_neq //.
  by rewrite /= !Pr_code_sample !dlet_null_ext.
Qed.

Local Opaque slh_strong_acc.

Lemma slh_strong_cover_no_key hedged q_s c answer :
  AdvOf (fun b => if b then slh_strong_cover hedged q_s else
    slh_cover_game slh_strong_acc hedged q_s (fun _ _ => false))
    (guard_calls slh_check_op c 1 answer) = 0%R.
Proof.
  apply: guard_adv_eq.
  simplify_linking.
  by rewrite !Pr_code_get /=.
Qed.
