(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.games

    Strong unforgeability beside the path-selecting EU-CMA experiment.
    The signing oracle additionally records every returned signature, paired
    with its message. Failed attempts retain the old attempt log and state
    changes but add no signature. SUF tests freshness of the returned pair;
    SAME also requires a previously attempted message. All interfaces,
    budgets and aborts are those of [path_rom.EUCMA_game]. The original
    [path_rom.canonical_forger] runs unchanged against either game. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.

Import PackageNotation path_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Experiment.
Context (S : path_rom_scheme).

Definition returned_loc :=
  mkloc 5000 ([::] : seq (ps_Msg S × ps_Sig S)).

Definition locations : Locations :=
  unionm (ps_locations S) [fmap returned_loc].

(** The message includes its context in the SHRINCS instance. The requested
    path is not part of a returned pair: the signature bytes encode it. *)
Definition freshness : Type :=
  seq (ps_Msg S) -> seq (ps_Msg S × ps_Sig S) ->
  (ps_Msg S × ps_Sig S) -> bool.

Definition suf_fresh : freshness :=
  fun _ returned candidate => candidate \notin returned.

Definition same_fresh : freshness :=
  fun attempts returned candidate =>
    (candidate.1 \in attempts) && (candidate \notin returned).

(** A ghost-log version of EU-CMA supplies the first summand of the split. *)
Definition eucma_fresh : freshness :=
  fun attempts _ candidate => candidate.1 \notin attempts.

Definition record_return (cm : ps_Msg S) (answer : option (ps_Sig S)) :
    raw_code ('option (ps_Sig S)) :=
  match answer with
  | None => ret None
  | Some sig =>
      returned ← get returned_loc ;;
      #put returned_loc := (cm, sig) :: returned ;;
      ret (Some sig)
  end.

Definition sign_body (q_s : nat) (q : ps_Msg S × 'bool) :
    raw_code ('option (ps_Sig S)) :=
  answer ← path_rom.sign_body S q_s q ;;
  record_return q.1 answer.

(** The old checker with the final message-freshness test replaced by
    [accept]. The extra log read is total; verification still precedes the
    experiment bit, even when [accept] rejects the candidate. *)
Definition check_body (accept : freshness)
    (candidate : ps_Msg S × ps_Sig S) : raw_code 'bool :=
  st ← getSome (ps_st_loc S) ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  #put ps_done_loc := true ;;
  attempts ← get (ps_log_loc S) ;;
  returned ← get returned_loc ;;
  if ps_message_valid S candidate.1 then
    md ← optional_lookup S
      (ps_verify_query S st.2 candidate.1 candidate.2) ;;
    ret (ps_verify_finish S st.2 candidate.1 candidate.2 md &&
      accept attempts returned candidate)
  else ret false.

Definition forge_body (accept : freshness) (bit : bool)
    (candidate : ps_Msg S × ps_Sig S) : raw_code 'bool :=
  verdict ← check_body accept candidate ;;
  ret (bit && verdict).

Definition experiment (accept : freshness) (q_s q_h : nat) (bit : bool) :
    game (I_EUCMA S).
Proof.
  notypeclasses refine [package locations;
    [ GEN ] : { ps_Setup S ~> ps_Pk S } (sp) {
      path_rom.gen_body S sp };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) } (q) {
      sign_body q_s q };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) } (x) {
      path_rom.hash_body S q_h x };
    [ FORGE ] : { ps_Msg S × ps_Sig S ~> 'bool } (candidate) {
      forge_body accept bit candidate }
  ].
  ssprove_valid.
  all: unfold forge_body, check_body, sign_body, record_return,
    path_rom.gen_body, path_rom.sign_body, path_rom.hash_body,
    optional_lookup, shared_lookup.
  all: ssprove_valid.
Defined.

Definition SUF_game (q_s q_h : nat) (bit : bool) : game (I_EUCMA S) :=
  experiment suf_fresh q_s q_h bit.

Definition SAME_game (q_s q_h : nat) (bit : bool) : game (I_EUCMA S) :=
  experiment same_fresh q_s q_h bit.

Definition EUCMA_logged_game (q_s q_h : nat) (bit : bool) : game (I_EUCMA S) :=
  experiment eucma_fresh q_s q_h bit.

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
  suf_fresh attempts returned candidate =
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
