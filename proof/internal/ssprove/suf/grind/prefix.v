(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.prefix

    The successful scan visits only a prefix. Every in-class trial below
    the selected index is cached with a rejected output. This remains
    true if two natural counters denote the same input. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind_shadow grind_search grind_query smtcr_shadow smtcr_table
  smtcr_seed_kernel smud_shadow completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr_shadow grind_shadow.
#[local] Open Scope package_scope.

Section Prefix.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool).

Definition cached h x y :=
  getm (row_table T (get_heap h (row_loc T))) x = Some y.

Lemma row_extends x y u :
  completed_preserves (fun h => cached h x y) (read_row T false u).
Proof.
move=> h hx out.
rewrite /read_row /=.
case hu: (getm (row_table T (get_heap h (row_loc T))) u) => [z|];
  first by move=> /in_dunit ->.
move=> /completed_dist_support [->|[z ho]]; first exact: hx.
move: ho => /in_dunit -> /=.
rewrite /cached get_set_heap_eq /row_table plant_table_cons setmE /=.
case: eqP => [he|_]; last exact: hx.
by move: hx; rewrite /cached he hu.
Qed.

Lemma row_source x y u h v s :
  (Some v, s) \in dinsupp (completed_run (read_row T false u) h) ->
  cached s x y -> cached h x y \/ x = u.
Proof.
rewrite /read_row /=.
case: (getm (row_table T (get_heap h (row_loc T))) u) => [z|];
  first by move=> /in_dunit [_ ->]; left.
move=> /completed_dist_support [ho|[z ho]]; first by rewrite -ho; left.
move: ho => /in_dunit [_ ->].
rewrite /cached get_set_heap_eq /row_table plant_table_cons setmE /=.
by case: eqP => [->|_]; [right | left].
Qed.

Context (t : th_T T) (m : Mb).

Lemma search_extends cs x y :
  completed_preserves (fun h => cached h x y)
    (search T Mb C enc prp false t m cs).
Proof. apply: search_preserves => i hc; exact: row_extends. Qed.

Context (hN : LosslessCode (th_dN T)).

Lemma search_trace k n h y i s :
  (Some (Some (y, i)), s) \in dinsupp
    (completed_run (search T Mb C enc prp false t m (iota n k)) h) ->
  (n <= i)%nat /\
  (forall j, (n <= j < i)%nat -> C (enc t m j).1 ->
    exists v, cached s (enc t m j) v /\ ~~ prp v) /\
  (forall x v, cached s x v -> cached h x v \/
    exists j, (n <= j <= i)%nat /\ C (enc t m j).1 /\ x = enc t m j).
Proof.
move: n h.
elim: k => [|k ih] n h.
- by move=> /in_dunit.
- rewrite /search.
  cbn [iota grind_scan.search].
  case hc: (C (enc t m n).1); last first.
  { move=> ho.
    have [hli [hp hf]] := ih n.+1 h ho.
    split; first exact: leq_trans (leqnSn _) hli.
    split.
    - move=> j /andP [hl hu] hj.
      case: (eqVneq j n) => [he|hne]; first by move: hj; rewrite he hc.
      apply: hp hj.
      by rewrite ltn_neqAle eq_sym hne hl hu.
    - move=> x v hx.
      case: (hf x v hx) => [hold|[j [/andP [hl hu] hj]]]; first by left.
      right; exists j; split => //.
      by rewrite (leq_trans (leqnSn _) hl) hu. }
  rewrite completed_run_bind.
  move=> /dinsupp_dlet [[[z|] h'] hz ho]; last by
    move: ho; rewrite -in_dinsupp => /in_dunit.
  move: ho; rewrite -in_dinsupp.
  case hzpr: (prp z).
  + (* The accepted trial ends the scan. *)
    move=> /in_dunit [_ he ->]; subst i.
    split; first exact: leqnn.
    split.
    * move=> j /andP [hl hu].
      by move: (leq_ltn_trans hl hu); rewrite ltnn.
    * move=> x v hx.
      case: (row_source x v _ _ _ _ hz hx) => [hold|he]; first by left.
      right; exists n; by rewrite leqnn.
  + (* The failed trial stays cached throughout the recursive scan. *)
    move=> ho.
    have [hli [hp hf]] := ih n.+1 h' ho.
    split; first exact: leq_trans (leqnSn _) hli.
    split.
    * move=> j /andP [hl hu] hj.
      case: (eqVneq j n) => [->|hne].
      -- exists z; split; last by rewrite hzpr.
         have hv := shadow_row_answer T hN (enc t m n) h z h' hz.
         exact: (search_extends (iota n.+1 k) _ z h' hv
           (Some (Some (y, i)), s) ho).
      -- apply: hp hj.
         by rewrite ltn_neqAle eq_sym hne hl hu.
    * move=> x v hx.
      case: (hf x v hx) => [hold|[j [/andP [hl hu] hj]]].
      -- case: (row_source x v _ _ _ _ hz hold) => [he|he]; first by left.
         right; exists n; by rewrite leqnn (leq_trans (leqnSn _) hli).
      -- right; exists j; split => //.
         by rewrite (leq_trans (leqnSn _) hl) hu.
Qed.

Context (anchor : th_T T -> th_T T)
  (decode : row_input T -> option (th_T T * row_input T)).
Context (decode_enc : forall t m i, C t -> C (enc t m i).1 ->
  decode (enc t m i) = Some (anchor t, enc t m i)).

Lemma search_rejected cap h y i s :
  C t ->
  (forall x v z, cached h x v -> decode x = Some (anchor t, z) -> False) ->
  (Some (Some (y, i)), s) \in dinsupp
    (completed_run (search T Mb C enc prp false t m (iota 0 cap)) h) ->
  forall x v z, cached s x v -> decode x = Some (anchor t, z) ->
    z != enc t m i -> ~~ prp v.
Proof.
move=> hc hf ho x v z hx hd hn.
have [_ [hp hs]] := search_trace cap 0 h y i s ho.
case: (hs x v hx) => [hold|[j [hj [hcj he]]]].
- by case: (hf x v z hold hd).
- subst x.
  move: hd; rewrite (decode_enc t m j hc hcj) => -[he].
  have hji : (0 <= j < i)%nat.
  { move/andP: hj => [hl hu].
    rewrite hl ltn_neqAle hu andbT /=.
    apply/negP => /eqP hji.
    by move: hn; rewrite -he hji eqxx. }
  have [v' [hv hv']] := hp j hji hcj.
  rewrite /cached in hx hv.
  by move: hv; rewrite hx => -[->].
Qed.

End Prefix.
