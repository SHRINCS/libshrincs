(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_coverage

    Forgetting the public context enlarges ITSR coverage without identifying
    any random-oracle inputs. The remaining coverage predicate matches one
    coordinate at a time, always in the candidate's instance. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.rom Require Import itsr_parser.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Open Scope package_scope.

Definition itsr_digest : choice_type := 'nat × 'list ('nat).

Definition itsr_coordinate (d : itsr_digest) (j : nat) : nat := nth 0 d.2 j.

Definition itsr_match (u v : itsr_digest) (j : nat) : bool :=
  (v.1 == u.1) && (itsr_coordinate v j == itsr_coordinate u j).

Definition itsr_covered (k : nat) (u : itsr_digest) (vs : seq itsr_digest) : bool :=
  all (fun j => has (fun v => itsr_match u v j) vs) (iota 0 k).

Definition shrincs_itsr_coordinates (digest : bytes 32) : itsr_digest :=
  let: (md, tree, leaf) := shrincs_itsr_digest digest in
  ((Z.to_nat (wunsigned tree) * 512 + Z.to_nat (wunsigned leaf))%nat,
    base_2b md 13 10).

Definition itsr_tag (m : kh_M shrincs_itsr_khf) (d : itsr_digest) (j : nat) :
    shrincs_itsr_entry :=
  (m.1, m.2.1, d.1, j, itsr_coordinate d j).

Lemma shrincs_itsr_parse_entries m digest :
  shrincs_itsr_parse m digest =
  fset [seq itsr_tag m (shrincs_itsr_coordinates digest) j | j <- iota 0 10].
Proof.
rewrite /shrincs_itsr_parse /shrincs_itsr_coordinates.
by case: (shrincs_itsr_digest digest) => [[md tree] leaf].
Qed.

Lemma itsr_covered_mono k u vs ws :
  {subset vs <= ws} -> itsr_covered k u vs -> itsr_covered k u ws.
Proof.
move=> hs /allP hv.
apply/allP => j hj.
have /hasP [v hvs hm] := hv j hj.
apply/hasP; exists v => //.
exact: hs.
Qed.

Lemma itsr_covered_nil u k : itsr_covered k.+1 u [::] = false.
Proof. by []. Qed.

Lemma itsr_covered_self k u : itsr_covered k u [:: u].
Proof.
apply/allP => j _.
by rewrite /itsr_match /= !eqxx.
Qed.

Lemma itsr_coverage_forget
    (log : seq (kh_M shrincs_itsr_khf * bytes 32)) m digest :
  fsubset (shrincs_itsr_parse m digest)
    (\bigcup_(x <- log) shrincs_itsr_parse x.1 x.2)%fset ->
  itsr_covered 10 (shrincs_itsr_coordinates digest)
    [seq shrincs_itsr_coordinates x.2 | x <- log].
Proof.
move/fsubsetP => hs.
apply/allP => j hj.
have he : itsr_tag m (shrincs_itsr_coordinates digest) j \in
    shrincs_itsr_parse m digest.
{ rewrite shrincs_itsr_parse_entries in_fset.
  apply/mapP; exists j => //. }
have /bigcupP [x hx _ he'] := hs _ he.
rewrite shrincs_itsr_parse_entries in_fset in he'.
have /mapP [j' hj' heq] := he'.
have hi := congr1 (fun e : shrincs_itsr_entry => e.1.1.2) heq.
have hjj := congr1 (fun e : shrincs_itsr_entry => e.1.2) heq.
have hv := congr1 (fun e : shrincs_itsr_entry => e.2) heq.
change (j = j') in hjj.
apply/hasP; exists (shrincs_itsr_coordinates x.2).
- apply/mapP; exists x => //.
- rewrite /itsr_match.
  change (((shrincs_itsr_coordinates x.2).1 ==
      (shrincs_itsr_coordinates digest).1) &&
    (itsr_coordinate (shrincs_itsr_coordinates x.2) j ==
      itsr_coordinate (shrincs_itsr_coordinates digest) j)).
  cbn [itsr_tag fst snd] in hi, hv.
  rewrite -hi eqxx /=.
  rewrite -hjj in hv.
  by rewrite hv eqxx.
Qed.
