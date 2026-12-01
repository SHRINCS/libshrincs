(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_union

    The adaptive win probability conditional on all full digest outputs
    is bounded by the finite sum of coverage and certified pull witnesses. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_parser itsr_fibre itsr_numeric itsr_certificate
  itsr_coverage_probability itsr_witness_probability itsr_witness_count
  itsr_finite_witness itsr_terminal_witness itsr_run_state itsr_tapes
  itsr_tape_certificate itsr_probability completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_certificate
  itsr_tapes itsr_tape_certificate itsr_run_state itsr_numeric
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope ring_scope.
#[local] Open Scope set_scope.

Definition itsr_pulled_event p q (B : {set 'I_q}) h :=
  [exists tau : {ffun itsr_set_type [the finType of 'I_q] B -> 'I_p},
    injectiveb tau &&
    pull_certificate (itsr_set_type [the finType of 'I_q] B)
      (fun i => nat_of_ord (sval i)) (fun i => nat_of_ord (tau i))
      (get_heap h pulls_loc)].

Section UnionBound.
Context (p q : nat) (b : bool)
  (us : {ffun 'I_q -> 32.-tuple byte_domain.byte_fin})
  (vs : {ffun 'I_p -> 32.-tuple byte_domain.byte_fin}).
Context (L : Locations) (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf))
  (A : choiceType) (c : raw_code A) (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c).
Let mu := completed_run
  (code_link c (trace_game shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse
    true p q b))
  (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs)).

Lemma fixed_pulled_event_bound (B : {set 'I_q}) :
  \P_[mu] (fun out => itsr_pulled_event p q B out.2) <=
    (p ^_ #|B|)%:R * inv_pow2 128 ^+ #|B|.
Proof.
apply: (le_trans (itsr_pr_exists _ _ mu _ _)).
apply: (le_trans (y :=
  \sum_(tau : {ffun itsr_set_type [the finType of 'I_q] B -> 'I_p} |
    injectiveb tau) inv_pow2 128 ^+ #|B|)).
- apply: ler_sum=>tau /injectiveP htau.
  have hn : injective (fun i => nat_of_ord (tau i)).
  { move=>i j hij; apply: htau; exact: val_inj. }
  have hb := fixed_tape_pull_bound shrincs_itsr_entry shrincs_itsr_parse p q b
    us vs _ (fun i => nat_of_ord (sval i)) (fun i => nat_of_ord (tau i)) hn
    L sepL A c vc.
  by move: hb; rewrite itsr_set_type_card itsr_pr_bool.
- rewrite sumr_const -mulr_natl.
  have hc : #|[pred tau : {ffun itsr_set_type [the finType of 'I_q] B -> 'I_p} |
      injectiveb tau]| = (p ^_ #|B|)%nat.
  { have he := @card_inj_ffuns (itsr_set_type [the finType of 'I_q] B)
      [the finType of 'I_p].
    rewrite itsr_set_type_card card_ord in he.
    rewrite -he; apply:eq_card=>tau; by rewrite inE. }
  by rewrite hc.
Qed.
End UnionBound.

Section Events.
Context (p q : nat)
  (us : {ffun 'I_q -> 32.-tuple byte_domain.byte_fin})
  (vs : {ffun 'I_p -> 32.-tuple byte_domain.byte_fin}).

Definition full_witness (a : 'I_q) (B : {set 'I_q}) (W : {set 'I_10}) s :=
  itsr_field_witness q p a B W (itsr_extend q a B W s)
    (itsr_full_fields q us,itsr_full_fields p vs).
Definition candidate_event m (a : 'I_q) h :=
  [exists B : {set 'I_q}, ((a \notin B) && (#|B| == m)) &&
  [exists W : {set 'I_10}, (m <= #|W|)%nat &&
  [exists s : {ffun itsr_set_type [the finType of 'I_10] W ->
    itsr_set_type [the finType of 'I_q] B}, itsr_surjective _ _ s &&
    (full_witness a B W s && itsr_pulled_event p q B h)]]].
Definition baseline_event :=
  [exists a : 'I_q, itsr_fields_covered p setT (itsr_fields (us a))
    (itsr_full_fields p vs)].
Definition win_event h := (baseline_event ||
  has (fun m => [exists a, candidate_event m a h])
    (iota 1 (minn 10 (minn q.-1 p))))%bool.

Lemma terminal_win_event h :
  run_state shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p q
    (pack_tape p q us vs) h -> get_heap h won_loc -> win_event h.
Proof.
move=>hr hw.
have [a [he|[B [W [s [tau [[hb ha hBW hs] [hti [ht hwi]]]]]]]]] :=
  terminal_finite_witness p q us vs h hr hw.
- apply/orP; left; apply/existsP; by exists a.
- apply/orP; right; apply/hasP; exists #|B|.
  + by rewrite mem_iota add1n ltnS.
  + apply/existsP; exists a; apply/existsP; exists B; apply/andP; split;
      first by rewrite ha eqxx.
    apply/existsP; exists W; apply/andP; split=>//.
    apply/existsP; exists s; apply/andP; split=>//.
    apply/andP; split=>//.
    apply/existsP; exists tau; apply/andP; split=>//; exact/injectiveP.
Qed.

Definition witness_cost (a : 'I_q) (B : {set 'I_q}) (W : {set 'I_10}) s :=
  (full_witness a B W s)%:R * ((p ^_ #|B|)%:R * inv_pow2 128 ^+ #|B|).
Definition candidate_cost m (a : 'I_q) :=
  \sum_(B : {set 'I_q} | (a \notin B) && (#|B| == m))
  \sum_(W : {set 'I_10} | (m <= #|W|)%nat)
  \sum_(s : {ffun itsr_set_type [the finType of 'I_10] W ->
    itsr_set_type [the finType of 'I_q] B} | itsr_surjective _ _ s)
    witness_cost a B W s.
Definition tape_cost :=
  (\sum_(a : 'I_q) (itsr_fields_covered p setT (itsr_fields (us a))
    (itsr_full_fields p vs))%:R) +
  \sum_(1 <= m < (minn 10 (minn q.-1 p)).+1)
  \sum_(a : 'I_q) candidate_cost m a.
End Events.

Section TapeBound.
Context (p q : nat) (b : bool)
  (us : {ffun 'I_q -> 32.-tuple byte_domain.byte_fin})
  (vs : {ffun 'I_p -> 32.-tuple byte_domain.byte_fin}).
Context (L : Locations) (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf))
  (A : choiceType) (c : raw_code A) (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c).
Let mu := completed_run
  (code_link c (trace_game shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse
    true p q b))
  (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q us vs)).

Lemma fixed_candidate_bound m a :
  \P_[mu] (fun out => candidate_event p q us vs m a out.2) <=
    candidate_cost p q us vs m a.
Proof.
apply: (le_trans (itsr_pr_exists _ _ mu _ _)); apply: ler_sum=>B hB.
apply: (le_trans (itsr_pr_exists _ _ mu _ _)); apply: ler_sum=>W hW.
apply: (le_trans (itsr_pr_exists _ _ mu _ _)); apply: ler_sum=>s hs.
rewrite itsr_pr_constant_and /witness_cost.
apply: ler_wpM2l; first exact:ler0n.
exact: fixed_pulled_event_bound p q b us vs L sepL A c vc B.
Qed.

Lemma fixed_tape_win_bound :
  \P_[mu] (fun out => get_heap out.2 won_loc) <= tape_cost p q us vs.
Proof.
apply: (le_trans (y := \P_[mu] (fun out => win_event p q us vs out.2))).
- apply: le_in_pr=>out hout hw; apply: terminal_win_event hw.
  exact: (fixed_tape_run_state shrincs_itsr_entry shrincs_itsr_parse p q b us vs
    L sepL A c vc out hout).
- apply: (le_trans (ler_pr_or (fun _ => baseline_event p q us vs)
    (fun out => has (fun m => [exists a, candidate_event p q us vs m a out.2])
      (iota 1 (minn 10 (minn q.-1 p)))) mu)).
  apply: lerD.
  + apply: (le_trans (itsr_pr_exists_all _ _ mu _)); apply:ler_sum=>a _.
    exact: itsr_pr_constant_le.
  + apply: (le_trans (itsr_pr_has _ _ mu _ _)).
    rewrite /index_iota subn1 /=.
    apply: ler_sum=>m _.
    apply: (le_trans (itsr_pr_exists_all _ _ mu _)); apply:ler_sum=>a _.
    exact: fixed_candidate_bound.
Qed.
End TapeBound.
