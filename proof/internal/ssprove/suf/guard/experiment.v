(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.guard.experiment

    The terminal bit follows every aborting operation in the SUF and SAME
    experiments. Canonical ideal success is zero, while ignored terminal
    answers and nonterminal oracles are bit-independent. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude guard.common guard.path_rom toolkit.probability
  games.canonical games.stateful_rom.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.suf Require Import games.
From mathcomp Require Import reals.
From mathcomp.experimental_reals Require Import distr realsum.

Import PackageNotation Shrincs.games.path_rom Shrincs.internal.ssprove.suf.games
  GRing.Theory Num.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Lemma forge_false S accept candidate h :
  dfst (Pr_code (forge_body S accept false candidate) h) true = 0%R.
Proof.
  unfold forge_body.
  apply: sf_bind_zero => verdict h'.
  by rewrite dPr_ret dunit1E.
Qed.

Lemma resolve_forge S accept q_s q_h bit candidate :
  resolve (val (experiment S accept q_s q_h bit))
    (mkopsig FORGE (ps_Msg S × ps_Sig S) 'bool) candidate =
  forge_body S accept bit candidate.
Proof. by simplify_linking. Qed.

Lemma ideal_zero S accept q_s q_h LA c vc :
  Pr' (canonical_forger S LA c vc ∘
    experiment S accept q_s q_h false)%sep true = 0%R.
Proof.
  apply: (terminal_adversary_zero (ps_Msg S × ps_Sig S) FORGE).
  - exists c.
    exact: ps_forger_run.
  - move=> candidate h.
    rewrite resolve_forge.
    exact: forge_false.
Qed.

Lemma advantage_success S accept q_s q_h LA c vc :
  AdvOf (experiment S accept q_s q_h) (canonical_forger S LA c vc) =
  Pr' (canonical_forger S LA c vc ∘
    experiment S accept q_s q_h true)%sep true.
Proof.
  by rewrite AdvE (ideal_zero S accept q_s q_h LA c vc)
    subr0 ger0_norm.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Ignored answers and protocol aborts *)

Lemma forge_ignore S accept candidate (T : choice_type) (c : raw_code T) :
  bind (forge_body S accept true candidate) (fun _ => c) =
  bind (forge_body S accept false candidate) (fun _ => c).
Proof. by rewrite /forge_body !bind_assoc. Qed.

Lemma terminal_no_key S accept bit candidate (T : choiceType)
    (k : bool -> raw_code T) h :
  get_heap h (ps_st_loc S) = None ->
  Pr_code (bind (forge_body S accept bit candidate) k) h = distr.dnull.
Proof.
  move=> hn.
  by rewrite /forge_body /check_body Pr_code_get hn /assertD /=
    Pr_code_sample dlet_null_ext.
Qed.

Section Guards.
Context (S : path_rom_scheme) (q_s q_h : nat).

(** This includes calls before setup, repeated terminal checks and
    executions that exhaust either counter. *)
Lemma experiment_calls accept (o : opsig) (x : src o) n answer :
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.internal.ssprove.suf.games.experiment S accept q_s q_h)
    (guard_calls o x n answer) = 0%R.
Proof.
  move=> ho.
  apply: guard_adv_eq.
  congr (Pr_code _ empty_heap).
  elim: n => [|n ih]; first by [].
  cbn [guard_repeat code_link].
  rewrite ih.
  rewrite /I_EUCMA in ho.
  fmap_invert ho.
  - (* GEN *)
    by simplify_linking.
  - (* SIGN *)
    by simplify_linking.
  - (* HASH *)
    by simplify_linking.
  - (* FORGE *)
    rewrite !resolve_forge.
    exact: forge_ignore.
Qed.

Lemma suf_calls (o : opsig) (x : src o) n answer :
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.internal.ssprove.suf.games.SUF_game S q_s q_h)
    (guard_calls o x n answer) = 0%R.
Proof. exact: experiment_calls. Qed.

Lemma same_calls (o : opsig) (x : src o) n answer :
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.internal.ssprove.suf.games.SAME_game S q_s q_h)
    (guard_calls o x n answer) = 0%R.
Proof. exact: experiment_calls. Qed.

Lemma logged_calls (o : opsig) (x : src o) n answer :
  fhas (I_EUCMA S) o ->
  AdvOf (Shrincs.internal.ssprove.suf.games.EUCMA_logged_game S q_s q_h)
    (guard_calls o x n answer) = 0%R.
Proof. exact: experiment_calls. Qed.

Lemma sign_budget_abort (q : ps_Msg S × 'bool) h st :
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (q_s <= get_heap h ps_scnt_loc)%nat ->
  Pr_code (sign_body S q_s q) h = Pr_code fail h.
Proof.
  move=> hst hd hq.
  rewrite /sign_body Pr_code_bind (ps_sign_budget_abort S q_s q h st hst hd hq).
  by rewrite !Pr_code_fail dlet_null_ext.
Qed.

(** Refusal consumes a slot and adds the attempted message. It leaves
    the successful-return log untouched. *)
Lemma sign_domain_refusal (q : ps_Msg S × 'bool) h st :
  get_heap h (ps_st_loc S) = Some st ->
  get_heap h ps_done_loc = false ->
  (get_heap h ps_scnt_loc < q_s)%nat ->
  ~~ ps_message_valid S q.1 ->
  Pr_code (sign_body S q_s q) h =
    Pr_code (ret None)
      (set_heap (set_heap h ps_scnt_loc (get_heap h ps_scnt_loc).+1)
        (ps_log_loc S) (q.1 :: get_heap h (ps_log_loc S))).
Proof.
  move=> hst hd hq hm.
  rewrite /sign_body Pr_code_bind
    (ps_sign_domain_refusal S q_s q h st hst hd hq hm).
  by rewrite {1}Pr_code_ret dlet_unit_ext.
Qed.

Lemma forge_after_forge accept bit candidate h :
  get_heap h ps_done_loc = true ->
  Pr_code (forge_body S accept bit candidate) h = Pr_code fail h.
Proof.
  move=> hd.
  rewrite /forge_body /check_body Pr_code_get.
  case: (get_heap h (ps_st_loc S)) => [st|] /=.
  - by rewrite Pr_code_get hd /= Pr_code_sample dlet_null_ext Pr_code_fail.
  - by rewrite Pr_code_sample dlet_null_ext Pr_code_fail.
Qed.

End Guards.

(* ------------------------------------------------------------------ *)
(** ** Terminal freshness *)

(** The only effect of the freshness test on real success is to filter
    the common verifier. A failed setup read or a repeated terminal call
    contributes zero for either value of the test. *)
Lemma forge_filter S accept candidate h :
  dfst (Pr_code (forge_body S accept true candidate) h) true =
  if accept (get_heap h (ps_log_loc S)) (get_heap h (returned_loc S)) candidate
  then dfst (Pr_code (check_body S (fun _ _ _ => true) candidate) h) true
  else 0%R.
Proof.
  rewrite /forge_body bind_ret /check_body !Pr_code_get.
  case: (get_heap h (ps_st_loc S)) => [st|].
  2: by rewrite Pr_code_fail /dmargin dlet_null_ext dnullE; case: (accept _ _ _).
  rewrite !Pr_code_get.
  case: (get_heap h ps_done_loc).
  1: by rewrite Pr_code_fail /dmargin dlet_null_ext dnullE; case: (accept _ _ _).
  rewrite !Pr_code_put !Pr_code_get !get_set_heap_neq //.
  case: (accept _ _ _); first by [].
  case: (ps_message_valid S candidate.1); last by rewrite dPr_ret dunit1E.
  apply: sf_bind_zero => md h'.
  by rewrite andbF dPr_ret dunit1E.
Qed.

Lemma suf_replay S candidate h :
  candidate \in get_heap h (returned_loc S) ->
  dfst (Pr_code (forge_body S (suf_fresh S) true candidate) h) true = 0%R.
Proof. by move=> hin; rewrite forge_filter /suf_fresh hin. Qed.

Lemma same_replay S candidate h :
  candidate \in get_heap h (returned_loc S) ->
  dfst (Pr_code (forge_body S (same_fresh S) true candidate) h) true = 0%R.
Proof. by move=> hin; rewrite forge_filter /same_fresh hin andbF. Qed.

Lemma same_unattempted S (candidate : ps_Msg S × ps_Sig S) h :
  candidate.1 \notin get_heap h (ps_log_loc S) ->
  dfst (Pr_code (forge_body S (same_fresh S) true candidate) h) true = 0%R.
Proof. by move=> hf; rewrite forge_filter /same_fresh (negbTE hf). Qed.
