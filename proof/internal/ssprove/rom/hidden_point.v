(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.hidden_point

    Independent hidden inputs with a separate forbidden set at each tweak.
    The loss is the sum of the slice sizes, rather than the number of
    targets times the entire query set. This is the fixed-transcript
    probability step of the SM-UD hidden-point coupling. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import
  probability fill_avoid fill_exchange.
From mathcomp Require Import reals distr realsum.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section HiddenInputs.
Context (K D : choice_type) (forbidden : K -> {fset D}).

Definition hidden_clean (m : chMap K D) : Prop :=
  forall k x, getm m k = Some x -> x \notin forbidden k.

Definition hidden_cost (js : seq K) : nat :=
  (\sum_(j <- js) size (forbidden j))%nat.

Lemma hidden_clean_set (m : chMap K D) (j : K) (x : D) :
  hidden_clean m -> x \notin forbidden j ->
  hidden_clean (setm m j x).
Proof.
move=> hm hx k y.
rewrite setmE.
case: eqP => [-> [<-] | _ hky].
- exact: hx.
- exact: hm k y hky.
Qed.

Context (N : nat) (hN : (0 < N)%nat) (d : dist D)
  (enc : 'I_N -> D) (henc : injective enc)
  (huniform : Pr_fst d = dmargin enc (uniform N).π2).

Lemma hidden_fill_split_le {T : choiceType} (js : seq K)
    (c : Axioms.R) (z : T) :
  0 <= c ->
  forall (m : chMap K D) (G0 G1 : chMap K D -> {distr T / Axioms.R}),
  hidden_clean m ->
  (forall sd, hidden_clean sd -> `|G0 sd z - G1 sd z| <= c) ->
  `|(\dlet_(sd <- Pr_fst (fill_code d js m)) G0 sd) z
    - (\dlet_(sd <- Pr_fst (fill_code d js m)) G1 sd) z|
  <= (hidden_cost js)%:R / N%:R + c.
Proof.
move=> hc.
elim: js => [|j js ih] m G0 G1 hm hgood.
- rewrite fill_code_nil Pr_fst_ret !dlet_unit_ext.
  rewrite /hidden_cost big_nil mul0r add0r.
  exact: hgood hm.
- rewrite !fill_dlet_cons_uniform.
  set c' := (hidden_cost js)%:R / N%:R + c.
  have hc' : 0 <= c'.
  { rewrite /c'.
    apply: addr_ge0 => //.
    by rewrite divr_ge0 ?ler0n. }
  apply: le_trans (finite_sample_split_le N hN D d enc henc huniform
    (forbidden j) c' z _ _ hc' _) _.
  + move=> x hx.
    apply: (ih (setm m j x) G0 G1 _ hgood).
    exact: hidden_clean_set hm hx.
  + by rewrite /c' /hidden_cost big_cons natrD mulrDl addrA.
Qed.

End HiddenInputs.

Section QuerySlices.
Context (K D : choice_type).

Definition hidden_query_slice (queries : seq (K × D)) (j : K) : {fset D} :=
  fset [seq q.2 | q <- queries & q.1 == j].

Lemma hidden_query_slice_size (queries : seq (K × D)) (j : K) :
  (size (hidden_query_slice queries j) <=
    count (fun q => q.1 == j) queries)%nat.
Proof.
apply: leq_trans (size_fset _) _.
by rewrite size_map size_filter.
Qed.

Lemma hidden_query_counts (js : seq K) (queries : seq (K × D)) :
  uniq js ->
  (\sum_(j <- js) count (fun q => q.1 == j) queries)%nat =
  count (fun q => q.1 \in js) queries.
Proof.
move=> hjs.
elim: queries => [|[k x] queries ih] /=.
- exact: big1.
- have heq : (\sum_(j <- js) (k == j : nat))%nat = count_mem k js.
  { rewrite -sum1_count [RHS]big_mkcond.
    apply: eq_bigr => j _.
    rewrite /pred1 /= eq_sym.
    by case: (k == j). }
  by rewrite big_split /= heq count_uniq_mem // ih.
Qed.

Lemma hidden_query_cost_le (js : seq K) (queries : seq (K × D)) :
  uniq js ->
  (hidden_cost K D (hidden_query_slice queries) js <= size queries)%nat.
Proof.
move=> hjs.
apply: leq_trans (_ :
  (\sum_(j <- js) count (fun q => q.1 == j) queries <= size queries)%nat).
- apply: leq_sum => j _.
  exact: hidden_query_slice_size.
- rewrite hidden_query_counts //.
  exact: count_size.
Qed.

Definition hidden_query_bad (queries : seq (K × D)) (m : chMap K D) : bool :=
  has (fun q => getm m q.1 == Some q.2) queries.

Lemma hidden_clean_query_bad (queries : seq (K × D)) (m : chMap K D) :
  hidden_clean K D (hidden_query_slice queries) m ->
  hidden_query_bad queries m = false.
Proof.
move=> hm.
apply/negbTE/hasPn => q hq.
apply/negP => /eqP heq.
have hn := hm q.1 q.2 heq.
have hx : q.2 \in hidden_query_slice queries q.1.
{ rewrite /hidden_query_slice in_fset.
  apply/mapP.
  exists q => //.
  by rewrite mem_filter eqxx hq. }
by move: hn; rewrite hx.
Qed.

Context (N : nat) (hN : (0 < N)%nat) (d : dist D)
  (enc : 'I_N -> D) (henc : injective enc)
  (huniform : Pr_fst d = dmargin enc (uniform N).π2).

Lemma hidden_query_split_le {T : choiceType} (js : seq K)
    (queries : seq (K × D)) (c : Axioms.R) (z : T)
    (G0 G1 : chMap K D -> {distr T / Axioms.R}) :
  uniq js -> 0 <= c ->
  (forall sd, hidden_clean K D (hidden_query_slice queries) sd ->
    `|G0 sd z - G1 sd z| <= c) ->
  `|(\dlet_(sd <- Pr_fst (fill_code d js emptym)) G0 sd) z
    - (\dlet_(sd <- Pr_fst (fill_code d js emptym)) G1 sd) z|
  <= (size queries)%:R / N%:R + c.
Proof.
move=> hjs hc hgood.
have hempty : hidden_clean K D (hidden_query_slice queries) emptym.
{ by move=> k x; rewrite emptymE. }
apply: le_trans (hidden_fill_split_le K D (hidden_query_slice queries)
  N hN d enc henc huniform js c z hc emptym G0 G1 hempty hgood) _.
rewrite lerD2r.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
rewrite ler_nat.
exact: hidden_query_cost_le hjs.
Qed.

(** For any fixed query transcript, independent hidden inputs at distinct
    targets are hit with probability at most the transcript length over N.
    Adaptive-game use additionally requires a shadow-transcript coupling. *)
Lemma hidden_query_bad_le (js : seq K) (queries : seq (K × D)) :
  uniq js ->
  Pr_fst (sd ← fill_code d js emptym ;;
    ret (hidden_query_bad queries sd)) true <= (size queries)%:R / N%:R.
Proof.
move=> hjs.
have hgood : forall sd : chMap K D,
    hidden_clean K D (hidden_query_slice queries) sd ->
    `|dunit (hidden_query_bad queries sd) true - dunit false true|
      <= (0 : Axioms.R).
{ move=> sd hsd.
  by rewrite (hidden_clean_query_bad queries sd hsd) subrr normr0. }
have hb := hidden_query_split_le js queries 0 true
  (fun sd => dunit (hidden_query_bad queries sd)) (fun _ => dunit false)
  hjs (lexx _) hgood.
have hz : (\dlet_(_ <- Pr_fst (fill_code d js emptym)) dunit false) true = 0.
{ apply: dlet_at0 => sd.
  by rewrite dunit1E. }
rewrite hz subr0 addr0 in hb.
rewrite Pr_fst_bind //.
under eq_dlet do rewrite Pr_fst_ret.
exact: le_trans (ler_norm _) hb.
Qed.

End QuerySlices.
