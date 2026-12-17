(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_chain

    Binding for a second opening of the same digits. Select a changed
    chain and walk both values to their common end. The honest walk
    from position zero contains the resulting collision target. *)

From Shrincs.internal.ssprove.lib Require Import prelude chain.core.

#[local] Open Scope nat_scope.

Section Binding.
Context (PP N : choice_type) (l w : nat) (F : PP -> nat -> nat -> N -> N)
  (z : N) (pp : PP).
Local Abbreviation walk := (chainc PP N w F pp).
Local Abbreviation sign := (sign_digits PP N l w F pp).
Local Abbreviation ends := (chain_ends PP N l w F pp).

Lemma sf_zeros_sigs i n (xs : seq N) :
  size xs = n -> sigs_of PP N w F pp i (nseq n 0) xs = xs.
Proof.
  elim: xs i n => [|x xs ih] i [|n] //= [hn].
  by congr (_ :: _); exact: (ih i.+1 n hn).
Qed.

Lemma sf_zeros_ends (xs : seq N) :
  size xs = l -> ends_of PP N w F pp 0 (nseq l 0) xs = ends xs.
Proof.
  move=> hx.
  rewrite (ends_of_from_sig PP N l) ?size_nseq //.
  apply: (@eq_from_nth _ z).
  - by rewrite size_ends_from_sig ?size_nseq // size_chain_ends_l.
  - rewrite size_ends_from_sig ?size_nseq // => i hi.
    rewrite ends_from_sig_nth ?size_nseq // nth_nseq hi subn0.
    rewrite /chain_ends (nth_map (0, z)) ?size_zip ?size_iota ?hx ?minnn //.
    by rewrite nth_zip ?size_iota ?hx // nth_iota // add0n.
Qed.

Definition sf_searchc (xs : seq N) (ds : seq nat) (ys : seq N) : option (nat * N) :=
  let sg := sign xs ds in
  if ohead [seq i <- iota 0 l | nth z ys i != nth z sg i] is Some i then
    let d := nth 0 ds i in
    match chain_searchc PP N w F pp i (nth z ys i) (nth z sg i) d (w.-1 - d) with
    | ChainColl k u _ => Some (q_index w (nseq l 0) i k, u)
    | ChainMeet => None
    end
  else None.

Lemma sf_searchcP xs ds ys tsum :
  size xs = l -> valid_msg l w tsum ds -> size ys = l ->
  ends_from_sig PP N l w F pp ds ys = ends xs -> ys != sign xs ds ->
  match sf_searchc xs ds ys with
  | Some (j, u) => exists t v,
      [/\ qnth (commit_queries PP N w F pp 0 (nseq l 0) xs) j = Some (t, v),
          u != v & Fc PP N w F pp t u = Fc PP N w F pp t v]
  | None => False
  end.
Proof.
  move=> hx hd hy he hne.
  have hds : size ds = l by case/and3P: hd => /eqP.
  have hsg := size_sign_digits_l PP N l w F pp xs ds hx hds.
  rewrite /sf_searchc.
  case ei: (ohead _) => [i|]; last first.
  { apply: (negP hne); apply/eqP; apply: (@eq_from_nth _ z); first by rewrite hy.
    rewrite hy => i hi; apply/eqP; apply/negPn/negP => hn.
    have hi' : i \in [seq j <- iota 0 l | nth z ys j != nth z (sign xs ds) j].
    { by rewrite mem_filter mem_iota add0n hn hi. }
    by case: (filter _ _) ei hi' => [|j t]. }
  have hmem := ohead_mem ei.
  rewrite mem_filter mem_iota /= add0n in hmem.
  move: hmem => /andP[hn hil].
  have hdw := valid_msg_digit l w tsum ds i hd hil.
  have hw : 0 < w := leq_ltn_trans (leq0n _) hdw.
  have hdw' : nth 0 ds i <= w.-1 by rewrite -ltnS prednK.
  have hs : nth z (sign xs ds) i = walk i (nth z xs i) 0 (nth 0 ds i).
  { rewrite /sign_digits (nth_map ((0, z), 0)) ?size_zip ?size_iota ?hx ?hds ?minnn //.
    by rewrite !nth_zip ?size_zip ?size_iota ?hx ?hds ?minnn // nth_iota // add0n. }
  have he' := congr1 (fun s => nth z s i) he.
  rewrite (ends_from_sig_nth PP N l w F pp ds ys z i hds hy hil)
    /chain_ends (nth_map (0, z)) ?size_zip ?size_iota ?hx ?minnn // in he'.
  rewrite nth_zip ?size_iota ?hx // nth_iota // add0n /= in he'.
  have hwalk : walk i (nth z ys i) (nth 0 ds i) (w.-1 - nth 0 ds i) =
      walk i (nth z (sign xs ds) i) (nth 0 ds i) (w.-1 - nth 0 ds i).
  { rewrite he' hs.
    by have := chainc_split PP N w F pp i (nth z xs i) 0 (nth 0 ds i) w.-1
      (leq0n _) hdw'; rewrite !subn0. }
  have hc := chain_searchcP PP N w F pp i _ _ _ _ hwalk.
  case: chain_searchc hc => [k u v|]; last by move=> heq; rewrite heq eqxx in hn.
  move=> [/andP[hdk hk] _ hv huv hcol].
  rewrite subnKC // in hk.
  exists (i, k), v; split => //.
  have [x hxi] := qnth_some xs i (ltac:(by rewrite hx)).
  have hq := qnth_commit_queries PP N w F pp 0 (nseq l 0) xs i k x
    (ltac:(by rewrite size_nseq)) (ltac:(by rewrite size_nseq)) hxi
    (ltac:(by rewrite nth_nseq hil leq0n hk)).
  rewrite add0n nth_nseq hil subn0 /sig_of_root in hq.
  rewrite hq hv hs (qnth_nth z _ _ _ hxi).
  by have := chainc_split PP N w F pp i x 0 (nth 0 ds i) k (leq0n _) hdk;
    rewrite !subn0 => ->.
Qed.

End Binding.
