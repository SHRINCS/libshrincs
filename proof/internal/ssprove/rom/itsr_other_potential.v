(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_other_potential

    HASH and ICHECK leave the first-pull certificate potential unchanged,
    including on aborted executions. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_entries itsr_charged itsr_checks itsr_certificate
  completed_potential completed_invariant completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_trace itsr_entries itsr_charged
  itsr_checks itsr_certificate GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Module itsr_other_potential.
Section OtherContracts.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).
Context (I : finType) (idx tau : I -> nat) (eps : Axioms.R).

Lemma charged_value frozen q x z :
  completed_preserves (fun h => pull_potential I idx tau eps h = z)
    (charged_read F frozen q x).
Proof.
move=> h he out hout; rewrite -he.
apply: pull_potential_transfer.
- exact: (charged_read_get F frozen q x h itsr_count_loc out
    erefl erefl erefl erefl hout).
- exact: (charged_read_get F frozen q x h pulls_loc out
    erefl erefl erefl erefl hout).
Qed.

Lemma entries_value frozen log z :
  completed_preserves (fun h => pull_potential I idx tau eps h = z)
    (itsr_trace.read_entries F E parse frozen log).
Proof.
move=> h he out hout; rewrite -he.
apply: pull_potential_transfer.
- exact: (entries_get F E parse frozen log h itsr_count_loc out
    erefl erefl erefl hout).
- exact: (entries_get F E parse frozen log h pulls_loc out
    erefl erefl erefl hout).
Qed.

Lemma hash_value frozen q x z :
  completed_preserves (fun h => pull_potential I idx tau eps h = z)
    (hash_body F frozen q x).
Proof.
move=> h he out; rewrite /hash_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
exact: (charged_value frozen q x z h he out).
Qed.

Lemma check_tail_value frozen q b x log z :
  completed_preserves (fun h => pull_potential I idx tau eps h = z)
    (check_tail F E parse frozen q b x log).
Proof.
rewrite /check_tail.
apply: completed_preserves_bind (charged_value frozen q x z) _.
move=> y; apply: completed_preserves_bind (entries_value frozen log z) _.
move=> entries h he out /= /in_dunit -> /=.
by rewrite pull_potential_put.
Qed.

Lemma check_value frozen q b x z :
  completed_preserves (fun h => pull_potential I idx tau eps h = z)
    (check_body F E parse frozen q b x).
Proof.
move=> h he out; rewrite /check_body; cbn [completed_run]; rewrite completed_assert.
case: (~~ get_heap h itsr_done_loc); last by move=> /in_dunit ->.
cbn [completed_run].
apply: (check_tail_value frozen q b x _ z _ _ out).
by rewrite !pull_potential_put.
Qed.

Lemma hash_contract frozen q x h : 0 <= eps ->
  contracts (pull_potential I idx tau eps) (hash_body F frozen q x) h.
Proof.
move=> he; apply: contracts_constant.
- exact: pull_value_ge0.
- move=> out hout.
  by rewrite (hash_value frozen q x _ h erefl out hout).
Qed.

Lemma check_contract frozen q b x h : 0 <= eps ->
  contracts (pull_potential I idx tau eps) (check_body F E parse frozen q b x) h.
Proof.
move=> he; apply: contracts_constant.
- exact: pull_value_ge0.
- move=> out hout.
  by rewrite (check_value frozen q b x _ h erefl out hout).
Qed.

End OtherContracts.
End itsr_other_potential.
