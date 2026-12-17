(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.games

    Split the logged experiment into candidates on attempted messages
    and candidates on fresh messages. The invariant relates the attempt
    and return logs through both successful and failed signing queries. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.

Import PackageNotation path_rom.
Export path_rom.logged.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Experiment.
Context (S : path_rom_scheme).

Definition same_fresh : freshness S :=
  fun attempts returned candidate =>
    (candidate.1 \in attempts) && (candidate \notin returned).

(** A ghost-log version of EU-CMA supplies the first summand of the split. *)
Definition eucma_fresh : freshness S :=
  fun attempts _ candidate => candidate.1 \notin attempts.

Definition SAME_game (q_s q_h : nat) (bit : bool) : game (I_EUCMA S) :=
  experiment S same_fresh q_s q_h bit.

Definition EUCMA_logged_game (q_s q_h : nat) (bit : bool) : game (I_EUCMA S) :=
  experiment S eucma_fresh q_s q_h bit.

(* ------------------------------------------------------------------ *)
(** ** The transcript invariant and disjoint events *)

Definition log_consistent (attempts : seq (ps_Msg S))
    (returned : seq (ps_Msg S × ps_Sig S)) : bool :=
  all (fun pair => pair.1 \in attempts) returned.

Lemma log_consistent_empty : log_consistent [::] [::].
Proof. by []. Qed.

Lemma log_consistent_attempt cm attempts returned :
  log_consistent attempts returned ->
  log_consistent (cm :: attempts) returned.
Proof.
  move=> hc.
  apply/allP => pair hp.
  by rewrite in_cons (allP hc pair hp) orbT.
Qed.

Lemma log_consistent_return cm sig attempts returned :
  log_consistent attempts returned -> cm \in attempts ->
  log_consistent attempts ((cm, sig) :: returned).
Proof. by move=> hc hm; rewrite /log_consistent /= hm. Qed.

Lemma fresh_not_returned attempts returned candidate :
  log_consistent attempts returned ->
  candidate.1 \notin attempts -> candidate \notin returned.
Proof.
  move=> hc hf.
  apply/negP => hin.
  by move: hf; rewrite (allP hc candidate hin).
Qed.

Lemma freshness_partition attempts returned candidate :
  log_consistent attempts returned ->
  suf_fresh S attempts returned candidate =
    (eucma_fresh attempts returned candidate ||
     same_fresh attempts returned candidate)%bool.
Proof.
  move=> hc.
  rewrite /suf_fresh /eucma_fresh /same_fresh.
  case hm: (candidate.1 \in attempts); first by [].
  have hf : candidate.1 \notin attempts by rewrite hm.
  by rewrite (fresh_not_returned attempts returned candidate hc hf).
Qed.

Lemma freshness_disjoint attempts returned candidate :
  eucma_fresh attempts returned candidate &&
    same_fresh attempts returned candidate = false.
Proof.
  rewrite /eucma_fresh /same_fresh.
  by case: (candidate.1 \in attempts).
Qed.

End Experiment.
