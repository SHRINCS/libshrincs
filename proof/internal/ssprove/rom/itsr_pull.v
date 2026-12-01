(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_pull

    Fixed challenge-time constraints remain rare under adaptive choices.
    Before each key draw, an arbitrary subprobability kernel may update the
    state and choose the required key. Thus this argument allows adaptive
    messages, prior keys and arbitrary additional private randomness; it
    never assumes independence between a pull event and observed digests. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From mathcomp Require Import reals distr realsum.

Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.

Lemma key_equality_probability (K : choiceType) (mu : {distr K / Axioms.R})
    (g : K) (f : K -> {distr bool / Axioms.R}) :
  (\dlet_(key <- mu) if key == g then f key else dunit false) true =
  mu g * f g true.
Proof.
rewrite dletE (psum_finseq (r := [:: g])).
- by [].
- move=> key; rewrite !inE => hn.
  case he: (key == g) => //.
  by move: hn; rewrite he dunit1E /= mulr0 eqxx.
- by rewrite big_seq1 eqxx ger0_norm // mulr_ge0.
Qed.

Section Schedule.
Context (K S : choiceType) (keys : {distr K / Axioms.R})
  (before : nat -> S -> {distr S / Axioms.R})
  (guess : nat -> S -> option K) (update : nat -> S -> K -> S).

Fixpoint key_schedule (flags : seq bool) (j : nat) (s : S) :
    {distr bool / Axioms.R} :=
  match flags with
  | [::] => dunit true
  | flag :: rest =>
      \dlet_(s' <- before j s)
      \dlet_(key <- keys)
        if flag then
          match guess j s' with
          | Some g => if key == g then key_schedule rest j.+1 (update j s' key)
                      else dunit false
          | None => dunit false
          end
        else key_schedule rest j.+1 (update j s' key)
  end.

Lemma key_schedule_bound (eps : Axioms.R) :
  0 <= eps -> (forall key, keys key <= eps) ->
  forall flags j s, key_schedule flags j s true <= eps ^+ count id flags.
Proof.
move=> heps hpoint.
elim=> [|flag rest ih] j s.
- by rewrite /key_schedule dunit1E eqxx expr0.
- cbn [key_schedule count].
  apply: dlet_support_le; first exact: exprn_ge0 heps.
  move=> s' _.
  case: flag.
  + case: (guess j s') => [g|].
    * rewrite key_equality_probability add1n exprS.
      apply: ler_pM; try exact: ge0_mu.
      -- exact: hpoint.
      -- exact: ih.
    * have -> : (\dlet_(_ <- keys) dunit false) true = 0.
      { apply: dlet_at0 => key.
        by rewrite dunit1E. }
      exact: exprn_ge0 heps.
  + rewrite add0n.
    apply: dlet_support_le; first exact: exprn_ge0 heps.
    move=> key _.
    exact: ih.
Qed.

End Schedule.

Definition injection_flags m p (f : {ffun 'I_m -> 'I_p}) : seq bool :=
  [seq j \in [set f i | i in 'I_m] | j <- enum 'I_p].

Lemma injection_flags_count m p (f : {ffun 'I_m -> 'I_p}) :
  injective f -> count id (injection_flags m p f) = m.
Proof.
move=> hf.
rewrite /injection_flags count_map /comp enumT -size_filter.
change (size (enum [set f i | i in 'I_m]) = m).
by rewrite -cardE card_imset // card_ord.
Qed.

Lemma injection_schedule_bound (K S : choiceType)
    (keys : {distr K / Axioms.R}) (before : nat -> S -> {distr S / Axioms.R})
    (guess : nat -> S -> option K) (update : nat -> S -> K -> S)
    (eps : Axioms.R) m p (f : {ffun 'I_m -> 'I_p}) j s :
  0 <= eps -> (forall key, keys key <= eps) -> injective f ->
  key_schedule K S keys before guess update (injection_flags m p f) j s true
    <= eps ^+ m.
Proof.
move=> heps hp hf.
rewrite -[in leRHS](injection_flags_count m p f hf).
exact: (key_schedule_bound K S keys before guess update eps heps hp).
Qed.

Lemma injection_count m p :
  #|[set f : {ffun 'I_m -> 'I_p} | injectiveb f]| = (p ^_ m)%nat.
Proof. by rewrite card_inj_ffuns !card_ord. Qed.

Lemma injection_schedule_sum (K S : choiceType)
    (keys : {distr K / Axioms.R}) (before : nat -> S -> {distr S / Axioms.R})
    (update : nat -> S -> K -> S) (eps : Axioms.R) m p
    (guess : {ffun 'I_m -> 'I_p} -> nat -> S -> option K) j s :
  0 <= eps -> (forall key, keys key <= eps) ->
  (\sum_(f : {ffun 'I_m -> 'I_p} | injectiveb f)
    key_schedule K S keys before (guess f) update (injection_flags m p f) j s true)
    <= (p ^_ m)%:R * eps ^+ m.
Proof.
move=> heps hp.
apply: (le_trans (y := \sum_(f : {ffun 'I_m -> 'I_p} | injectiveb f) eps ^+ m)).
- apply: ler_sum => f /injectiveP hf.
  exact: (injection_schedule_bound K S keys before (guess f) update
    eps m p f j s heps hp hf).
- rewrite sumr_const -mulr_natl.
  have hc := injection_count m p.
  by rewrite cardsE in hc; rewrite hc.
Qed.
