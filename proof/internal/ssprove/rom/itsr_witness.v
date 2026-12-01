(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_witness

    A covered candidate that is not covered by the fresh tape has a nonempty
    finite witness: missing positions map onto distinct pulled direct-query
    indices. This is a deterministic statement; it assumes no independence
    between adaptive pulls and the digest values. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.rom Require Import itsr_coverage.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Witness.
Context (k : nat) (u : itsr_digest) (vs : seq itsr_digest)
  (U : nat -> itsr_digest) (bs : seq nat).

Definition missing_positions :=
  [seq j <- iota 0 k | ~~ has (fun v => itsr_match u v j) vs].

Definition select_pull j :=
  nth 0 bs (find (fun b => itsr_match u (U b) j) bs).

Definition witness_indices := undup [seq select_pull j | j <- missing_positions].

Lemma missing_positions_uniq : uniq missing_positions.
Proof. exact: filter_uniq (iota_uniq _ _). Qed.

Lemma missing_positions_size : size missing_positions <= k.
Proof. by rewrite /missing_positions size_filter -{2}(size_iota 0 k); exact: count_size. Qed.

Lemma missing_positions_nonempty :
  ~~ itsr_covered k u vs -> missing_positions != [::].
Proof.
rewrite /itsr_covered /missing_positions -has_predC.
by rewrite -size_filter_gt0 -size_eq0 lt0n.
Qed.

Lemma missing_positions_rest j :
  j \in iota 0 k -> j \notin missing_positions ->
  has (fun v => itsr_match u v j) vs.
Proof.
move=> hj.
by rewrite /missing_positions mem_filter hj andbT negbK.
Qed.

Lemma select_pull_spec j :
  itsr_covered k u (vs ++ [seq U b | b <- bs]) ->
  j \in missing_positions ->
  select_pull j \in bs /\ itsr_match u (U (select_pull j)) j.
Proof.
move=> /allP hc.
rewrite /missing_positions mem_filter => /andP[hn hj].
have hm := hc j hj.
rewrite has_cat (negbTE hn) /= has_map in hm.
have hf : find (fun b => itsr_match u (U b) j) bs < size bs.
{ by rewrite -has_find. }
split.
- exact: mem_nth hf.
- exact: nth_find hm.
Qed.

Lemma witness_indices_uniq : uniq witness_indices.
Proof. exact: undup_uniq. Qed.

Lemma witness_indices_size : size witness_indices <= size missing_positions.
Proof. have h := size_undup [seq select_pull j | j <- missing_positions].
by rewrite size_map in h. Qed.

Lemma witness_indices_nonempty :
  ~~ itsr_covered k u vs -> witness_indices != [::].
Proof.
move/missing_positions_nonempty => hm.
apply/eqP => he.
have hs := congr1 size (undup_nil he).
rewrite size_map /= in hs.
by move: hm; rewrite -size_eq0 hs eqxx.
Qed.

Lemma witness_indices_sub :
  itsr_covered k u (vs ++ [seq U b | b <- bs]) ->
  {subset witness_indices <= bs}.
Proof.
move=> hc b.
rewrite /witness_indices mem_undup => /mapP[j hj ->].
exact: (select_pull_spec j hc hj).1.
Qed.

Lemma witness_excludes_candidate a :
  itsr_covered k u (vs ++ [seq U b | b <- bs]) ->
  a \notin bs -> a \notin witness_indices.
Proof.
move=> hc ha; apply/negP => hb.
by move: ha; rewrite (witness_indices_sub hc a hb).
Qed.

Lemma witness_surjection b :
  b \in witness_indices <->
  exists j, j \in missing_positions /\ select_pull j = b.
Proof.
rewrite /witness_indices mem_undup.
split.
- move/mapP => [j hj he].
  by exists j; split.
- move=> [j [hj he]].
  by apply/mapP; exists j.
Qed.

Lemma witness_constraint j :
  itsr_covered k u (vs ++ [seq U b | b <- bs]) ->
  j \in missing_positions ->
  select_pull j \in witness_indices /\ itsr_match u (U (select_pull j)) j.
Proof.
move=> hc hj; split.
- rewrite /witness_indices mem_undup.
  apply/mapP; exists j => //.
- exact: (select_pull_spec j hc hj).2.
Qed.

Lemma witness_instance b :
  itsr_covered k u (vs ++ [seq U b | b <- bs]) ->
  b \in witness_indices -> (U b).1 = u.1.
Proof.
move=> hc /witness_surjection [j [hj <-]].
have /andP[/eqP hi _] := (select_pull_spec j hc hj).2.
exact: hi.
Qed.

Lemma witness_indices_pool_size :
  itsr_covered k u (vs ++ [seq U b | b <- bs]) ->
  size witness_indices <= size bs.
Proof.
move=> hc.
apply: uniq_leq_size; first exact: witness_indices_uniq.
exact: witness_indices_sub hc.
Qed.

Lemma witness_size_bound d p :
  itsr_covered k u (vs ++ [seq U b | b <- bs]) ->
  {subset bs <= iota 0 d} -> size bs <= p ->
  size witness_indices <= minn k (minn d p).
Proof.
move=> hc hd hp.
rewrite !leq_min.
apply/andP; split.
- exact: leq_trans witness_indices_size missing_positions_size.
- apply/andP; split.
  + rewrite -(size_iota 0 d).
    apply: uniq_leq_size; first exact: witness_indices_uniq.
    move=> b hb; exact: hd _ (witness_indices_sub hc b hb).
  + exact: leq_trans (witness_indices_pool_size hc) hp.
Qed.

End Witness.
