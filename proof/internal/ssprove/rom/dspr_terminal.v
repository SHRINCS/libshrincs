(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_terminal

    The terminal signed contribution is twice the conditional singleton
    probability minus one. Refusals and true guesses contribute zero. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability toolkit.lossless.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle dspr dspr_completion
  dspr_state dspr_slice dspr_numeric.
From mathcomp Require Import reals distr realsum.

Import PackageNotation dspr_rom GRing.Theory Num.Theory Order.POrderTheory Order.TotalTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Lemma dspr_bool_complement (mu : {distr bool / Axioms.R}) :
  dweight mu = 1 -> mu true = 1 - mu false.
Proof.
move=> hw.
rewrite [in RHS]pr_pred1 -hw -pr_predC.
have he : pred1 true =1 predC (pred1 false) by case.
by rewrite pr_pred1 (eq_pr mu he).
Qed.

Lemma dspr_bool_post (c : raw_code 'bool) h b guess :
  dfst (Pr_code (sp ← c ;; ret (if b then sp == guess else sp)) h) true =
  if b then if guess then dfst (Pr_code c h) true else dfst (Pr_code c h) false
  else dfst (Pr_code c h) true.
Proof.
case: b; case: guess; rewrite Pr_code_bind dfst_dlet_commut dmarginE !dletE;
  apply: eq_psum => [[sp h']];
  rewrite Pr_code_ret dmargin_dunit !dunit1E /=;
  by case: sp.
Qed.

Section Terminal.
Context (T : thf) (encode : dspr.node -> th_M T) (q : nat).

Definition dspr_terminal_target (candidate : nat * bool) (h : heap) :=
  if get_heap h dspr.done_loc then None else
  if get_heap h dspr.revealed_loc then
    match get_heap h (dspr.pp_loc T) with
    | None => None
    | Some pp =>
      match getm (get_heap h (dspr.targets_loc T)) candidate.1 with
      | None => None
      | Some (t,x) =>
        if (get_heap h count_loc < q)%nat then Some (pp,t,x) else None
      end
    end
  else None.

Definition dspr_absence pp t x h :=
  dfst (Pr_code (has_second_preimage T encode pp t x) h) false.

Lemma dspr_second_frame pp t x h h' :
  get_heap h' (map_loc T) = get_heap h (map_loc T) ->
  dfst (Pr_code (has_second_preimage T encode pp t x) h') =
  dfst (Pr_code (has_second_preimage T encode pp t x) h).
Proof. move=> hm; by rewrite !dspr_second_output hm. Qed.

Context (hd : LosslessCode (th_dN T)).

Lemma dspr_second_true pp t x h :
  dfst (Pr_code (has_second_preimage T encode pp t x) h) true =
  1 - dspr_absence pp t x h.
Proof.
apply: dspr_bool_complement.
rewrite pr_dmargin.
exact: dspr_second_weight.
Qed.

Lemma dspr_check_probability b candidate h :
  dfst (Pr_code (check_body T encode q b candidate) h) true =
  match dspr_terminal_target candidate h with
  | None => 0
  | Some (pp,t,x) =>
    if b then if candidate.2 then 1 - dspr_absence pp t x h else dspr_absence pp t x h
    else 1 - dspr_absence pp t x h
  end.
Proof.
have hz : dfst (dnull : {distr (bool * heap) / Axioms.R}) true = 0.
{ by rewrite dmarginE dlet_null_ext dnullE. }
rewrite /dspr_terminal_target /check_body Pr_code_get.
case: (get_heap h dspr.done_loc) => /=; first
  by rewrite Pr_code_sample dlet_null_ext hz.
rewrite Pr_code_get.
case: (get_heap h dspr.revealed_loc) => /=; last
  by rewrite Pr_code_sample dlet_null_ext hz.
rewrite Pr_code_get.
case: (get_heap h (dspr.pp_loc T)) => [pp|] /=; last
  by rewrite Pr_code_sample dlet_null_ext hz.
rewrite Pr_code_get Pr_code_put.
case: (getm (get_heap h (dspr.targets_loc T)) candidate.1) => [[t x]|] /=; last
  by rewrite dPr_ret dunit1E.
rewrite /charge /rom_charge Pr_code_get get_set_heap_neq //.
case: (get_heap h count_loc < q)%nat => /=; last
  by rewrite Pr_code_sample dlet_null_ext hz.
rewrite Pr_code_put dspr_bool_post.
have hm : get_heap (set_heap (set_heap h dspr.done_loc true)
    count_loc (get_heap h count_loc).+1) (map_loc T) = get_heap h (map_loc T)
  by rewrite !get_set_heap_neq.
rewrite (dspr_second_frame pp t x h _ hm) dspr_second_true.
by case: b; case: candidate.2.
Qed.

Lemma dspr_check_signed candidate h :
  dfst (Pr_code (check_body T encode q true candidate) h) true -
  dfst (Pr_code (check_body T encode q false candidate) h) true =
  match dspr_terminal_target candidate h with
  | None => 0
  | Some (pp,t,x) => if candidate.2 then 0 else 2 * dspr_absence pp t x h - 1
  end.
Proof.
rewrite !dspr_check_probability.
case: (dspr_terminal_target candidate h) => [[[pp t] x]|]; last by rewrite subrr.
case: candidate.2; first by rewrite subrr.
ring.
Qed.

End Terminal.

Lemma dspr_terminal_ready T q candidate h pp t x :
  dspr_terminal_target T q candidate h = Some (pp,t,x) ->
  get_heap h (dspr.pp_loc T) = Some pp /\
  getm (get_heap h (dspr.targets_loc T)) candidate.1 = Some (t,x) /\
  (get_heap h count_loc < q)%nat.
Proof.
rewrite /dspr_terminal_target.
case: (get_heap h dspr.done_loc) => //=.
case: (get_heap h dspr.revealed_loc) => //=.
case hp: (get_heap h (dspr.pp_loc T)) => [pp'|] //.
case ht: (getm (get_heap h (dspr.targets_loc T)) candidate.1) => [[t' x']|] //.
case hq: (get_heap h count_loc < q)%nat => //.
move=> heq; split; first congruence.
case: heq => _ <- <-.
by split.
Qed.

Section Bound.
Context (T : thf) (encode : dspr.node -> th_M T) (he : injective encode)
  (C : th_T T -> bool) (q N : nat) (hN : (1 < N)%nat)
  (hcard : #|dspr.finite_node| = N)
  (hd : LosslessCode (th_dN T))
  (enc : 'I_N -> th_N T) (hinj : injective enc)
  (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).

Lemma dspr_terminal_bound candidate h :
  dspr_state T encode C N enc h ->
  dfst (Pr_code (check_body T encode q true candidate) h) true -
  dfst (Pr_code (check_body T encode q false candidate) h) true <= dspr_U N (q-1).
Proof.
move=> hh.
have hu0 : 0 <= dspr_U N (q-1) by rewrite /dspr_U le_max lexx.
rewrite (dspr_check_signed T encode q hd).
case htarg: (dspr_terminal_target T q candidate h) => [[[pp t] x]|]; last exact: hu0.
case: candidate.2; first exact: hu0.
case: (dspr_terminal_ready T q candidate h pp t x htarg) => hp [ht hq].
case: (dspr_state_targets T encode C N enc h hh candidate.1 t x ht) => hc [pp' [i [hp' hx]]].
have hepp : pp' = pp by congruence.
subst pp'.
have habs := dspr_second_absence T encode hd N (ltnW hN) enc hinj hu pp t x h i hx.
have hbudget := dspr_missing_budget T encode he C N enc h pp t hh hc.
rewrite hcard in hbudget.
have hcount : (get_heap h count_loc <= q-1)%nat by rewrite leq_subRL ?add1n //; exact: leq_trans (ltn0Sn _) hq.
have hk : (N-1-(q-1) <= size (missing_keys T encode pp t (get_heap h (map_loc T))))%nat.
{ rewrite leq_subLR addnC.
  exact: leq_trans hbudget (leq_add (leqnn _) hcount). }
case/andP: (dspr_absence_factor N (ltnW hN)) => ha ha1.
have hpow := ler_wiXn2l ha ha1 hk.
have hr := le_trans habs hpow.
apply: le_trans (_ : 2 * (1-1/N%:R) ^+ (N-1-(q-1)) - 1 <= _).
- rewrite lerD2r; apply: ler_wpM2l hr; by [].
- by rewrite /dspr_U le_max lexx orbT.
Qed.

End Bound.
