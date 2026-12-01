(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_table

    Pure consistency of origin labels, sampled slots and the public lazy
    table. Fresh reservations preserve injectivity; sampling an assigned
    slot updates exactly the corresponding public-table entry. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import itsr itsr_trace.

Import itsr_rom itsr_trace.

Module itsr_table.
Section TableConsistency.
Context (F : khf).

Definition origin_unique (origins : chMap (hash_input F) slot) :=
  forall x z s, getm origins x = Some s -> getm origins z = Some s -> x = z.

Definition table_agrees (origins : chMap (hash_input F) slot)
    (tape : chMap slot (kh_N F)) (table : chMap (hash_input F) (kh_N F)) :=
  forall x, getm table x =
    if getm origins x is Some s then getm tape s else None.

Definition slots_before p q (s : slot) :=
  if s.1 then (s.2 < p)%nat else (s.2 < q)%nat.

Lemma origin_register_unique origins x s :
  origin_unique origins -> getm origins x = None ->
  (forall z, getm origins z != Some s) ->
  origin_unique (setm origins x s).
Proof.
move=> hu hx hs a b t.
rewrite !setmE.
case ha : (a == x); case hb : (b == x).
- by move=> _ _; rewrite (eqP ha) (eqP hb).
- move=> [he] hb'.
  have := hs b; by rewrite hb' he eqxx.
- move=> ha' [he].
  have := hs a; by rewrite ha' he eqxx.
- exact: hu.
Qed.

Lemma table_register_agrees origins tape table x s :
  table_agrees origins tape table -> getm origins x = None -> getm tape s = None ->
  table_agrees (setm origins x s) tape table.
Proof.
move=> ha hx hs z; rewrite setmE.
case hz : (z == x); last exact: ha.
by rewrite (eqP hz) (ha x) hx hs.
Qed.

Lemma table_read_agrees origins tape table x s y :
  origin_unique origins -> table_agrees origins tape table ->
  getm origins x = Some s ->
  table_agrees origins (setm tape s y) (setm table x y).
Proof.
move=> hu ha hx z; rewrite setmE.
case hz : (z == x).
- by rewrite (eqP hz) hx setmE eqxx.
- rewrite (ha z).
  case ho : (getm origins z) => [t|]; last by [].
  rewrite setmE.
  have hts : t != s.
  { apply/eqP=> he.
    have he' : z = x by apply: hu; [rewrite ho he | exact hx].
    by rewrite he' eqxx in hz. }
  by rewrite (negbTE hts).
Qed.

Definition origins_bounded p q (origins : chMap (hash_input F) slot) :=
  forall x s, getm origins x = Some s -> slots_before p q s.
Definition tape_bounded p q (tape : chMap slot (kh_N F)) :=
  forall s y, getm tape s = Some y -> slots_before p q s.

Lemma origins_fresh p q origins s :
  origins_bounded p q origins -> ~~ slots_before p q s ->
  forall x, getm origins x != Some s.
Proof.
move=> hb hs x; apply/eqP=> he.
have := hb x s he; by rewrite (negbTE hs).
Qed.

Lemma tape_fresh p q tape s :
  tape_bounded p q tape -> ~~ slots_before p q s -> getm tape s = None.
Proof.
move=> hb hs; case he : (getm tape s) => [y|]; last by [].
have := hb s y he; by rewrite (negbTE hs).
Qed.

Lemma slots_before_mono p q p' q' s :
  (p <= p')%nat -> (q <= q')%nat -> slots_before p q s -> slots_before p' q' s.
Proof.
move=> hp hq; rewrite /slots_before; case: s => [b i] /=; case: b.
- move=> hi; exact: leq_trans hi hp.
- move=> hi; exact: leq_trans hi hq.
Qed.

Lemma origins_bound_mono p q p' q' origins :
  (p <= p')%nat -> (q <= q')%nat ->
  origins_bounded p q origins -> origins_bounded p' q' origins.
Proof. move=> hp hq hb x s hx; exact: slots_before_mono hp hq (hb x s hx). Qed.

Lemma tape_bound_mono p q p' q' tape :
  (p <= p')%nat -> (q <= q')%nat ->
  tape_bounded p q tape -> tape_bounded p' q' tape.
Proof. move=> hp hq hb s y hs; exact: slots_before_mono hp hq (hb s y hs). Qed.

Lemma origins_bound_set p q origins x s :
  origins_bounded p q origins -> slots_before p q s ->
  origins_bounded p q (setm origins x s).
Proof.
move=> hb hs z t; rewrite setmE.
case hz : (z == x); first by move=> [<-].
exact: hb.
Qed.

Lemma tape_bound_set p q tape s y :
  tape_bounded p q tape -> slots_before p q s ->
  tape_bounded p q (setm tape s y).
Proof.
move=> hb hs t z; rewrite setmE.
case ht : (t == s); first by move=> _; rewrite (eqP ht).
exact: hb.
Qed.

Definition table_invariant p q origins tape table :=
  origin_unique origins /\ table_agrees origins tape table /\
  origins_bounded p q origins /\ tape_bounded p q tape.

Lemma table_invariant_empty p q : table_invariant p q emptym emptym emptym.
Proof.
split; first by move=> x z s; rewrite emptymE.
split; first by move=> x; rewrite !emptymE.
split; by move=> x y; rewrite emptymE.
Qed.

Lemma table_invariant_mono p q p' q' origins tape table :
  (p <= p')%nat -> (q <= q')%nat -> table_invariant p q origins tape table ->
  table_invariant p' q' origins tape table.
Proof.
move=> hp hq [hu [ha [ho ht]]]; split; first exact hu.
split; first exact ha.
split; [exact: origins_bound_mono hp hq ho | exact: tape_bound_mono hp hq ht].
Qed.

Lemma table_invariant_register p q p' q' origins tape table x s :
  (p <= p')%nat -> (q <= q')%nat ->
  table_invariant p q origins tape table ->
  ~~ slots_before p q s -> slots_before p' q' s -> getm origins x = None ->
  table_invariant p' q' (setm origins x s) tape table.
Proof.
move=> hp hq [hu [ha [ho ht]]] hf hs hx.
split.
- apply: origin_register_unique hu hx _.
  exact: origins_fresh ho hf.
- split.
  + apply: table_register_agrees ha hx _.
    exact: tape_fresh ht hf.
  + split.
    * apply: origins_bound_set _ hs; exact: origins_bound_mono hp hq ho.
    * exact: tape_bound_mono hp hq ht.
Qed.

Lemma table_invariant_read p q origins tape table x s y :
  table_invariant p q origins tape table -> getm origins x = Some s ->
  table_invariant p q origins (setm tape s y) (setm table x y).
Proof.
move=> [hu [ha [ho ht]]] hx; split; first exact hu.
split; first exact: table_read_agrees hu ha hx.
split; first exact ho.
apply: tape_bound_set ht _; exact: ho x s hx.
Qed.

Lemma table_agrees_missing origins tape table x s :
  table_agrees origins tape table -> getm origins x = Some s ->
  getm table x = None -> s \notin domm tape.
Proof.
move=> ha hx hm; apply/dommPn.
by move: hm; rewrite (ha x) hx.
Qed.

End TableConsistency.
End itsr_table.
