(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_terminal_witness

    A terminal win yields either challenge-only coverage or a finite digest
    witness with an injective certificate of actual first-pull times. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_table itsr_parser itsr_coverage itsr_certificate itsr_fibre
  itsr_coverage_probability itsr_witness_probability itsr_witness_count
  itsr_finite_witness itsr_run_state itsr_terminal itsr_frozen_answers
  itsr_frozen itsr_classification itsr_history itsr_tapes.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_table itsr_frozen
  itsr_classification itsr_terminal itsr_frozen_answers itsr_tapes
  itsr_history itsr_run_state itsr_certificate.
#[local] Open Scope set_scope.

Lemma assigned_coverage_match h (log : seq (hash_input shrincs_itsr_khf)) m y :
  fsubset (shrincs_itsr_parse m y)
    (tape_entries shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse h log) ->
  forall j : 'I_10, exists x s z,
  x \in log /\ getm (get_heap h (origins_loc shrincs_itsr_khf)) x = Some s /\
  getm (get_heap h (tape_loc shrincs_itsr_khf)) s = Some z /\
  itsr_field_match (itsr_fields y) (itsr_fields z) j.
Proof.
move/fsubsetP=>hc j.
have hj : (j : nat) \in iota 0 10 by rewrite mem_iota leq0n add0n ltn_ord.
have hin : itsr_tag m (shrincs_itsr_coordinates y) j \in shrincs_itsr_parse m y.
{ rewrite shrincs_itsr_parse_entries in_fset; apply/mapP; exists (j : nat)=>//. }
have /bigcupP [x hx _ he] := hc _ hin.
move: he; rewrite /assigned_entries.
case ho: (getm (get_heap h (origins_loc shrincs_itsr_khf)) x)=>[s|];
  last by rewrite in_fset0.
case ht: (getm (get_heap h (tape_loc shrincs_itsr_khf)) s)=>[z|];
  last by rewrite in_fset0.
rewrite shrincs_itsr_parse_entries in_fset=>/mapP [j' hj' heq].
have hi := congr1 (fun e : shrincs_itsr_entry => e.1.1.2) heq.
have hjj := congr1 (fun e : shrincs_itsr_entry => e.1.2) heq.
have hv := congr1 (fun e : shrincs_itsr_entry => e.2) heq.
change (nat_of_ord j = j') in hjj.
exists x,s,z; split=>//; split=>//; split=>//.
rewrite /itsr_field_match -itsr_match_fields !itsr_coordinate_fields_pin /itsr_match.
cbn [itsr_tag fst snd] in hi,hv.
rewrite -hi eqxx /=.
rewrite -hjj in hv.
by rewrite hv eqxx.
Qed.

Definition pulled_set q h :=
  [set i : 'I_q | isSome (getm (get_heap h pulls_loc) (nat_of_ord i))].

Lemma terminal_mixed_coverage p q us vs h :
  run_state shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p q
    (pack_tape p q us vs) h ->
  get_heap h won_loc -> exists a : 'I_q, a \notin pulled_set q h /\
  forall j,
  ([exists i, itsr_field_match (itsr_fields (us a)) (itsr_fields (vs i)) j] ||
    [exists i, (i \in pulled_set q h) &&
      itsr_field_match (itsr_fields (us a)) (itsr_fields (us i)) j])%bool.
Proof.
move=> [hf [hc [hh [ht he]]]] hw.
have [hu [hb [hp hq]]] := frozen_origins _ p q h hf.
have [_ [x [[b i] [y [hcan [hox [hty [hnx hcov]]]]]]]] := ht hw.
have hclass := hc.1 x.
rewrite hox /= in hclass.
case: b hox hty hclass=>hox hty hclass.
- by rewrite hclass in hnx.
have hi : (i < q)%nat := leq_trans (hb x (direct_slot i) hox) hq.
pose a : 'I_q := Ordinal hi.
have hya : y = us a.
{ rewrite he (pack_tape_direct p q us vs a) in hty; by case: hty. }
exists a; split.
- rewrite /= in hclass; by rewrite /pulled_set inE -hclass.
- move=>j.
  have [z [s [v [hz [hoz [htz hm]]]]]] := assigned_coverage_match h _ _ _ hcov j.
  have hs := hb z s hoz.
  case: s hoz htz hs=>[b n] hoz htz hs.
  case: b hoz htz hs=>hoz htz hs.
  + have hn : (n < p)%nat := leq_trans hs hp.
    pose t : 'I_p := Ordinal hn.
    have hv : v = vs t.
    { rewrite he (pack_tape_challenge p q us vs t) in htz; by case: htz. }
    apply/orP; left; apply/existsP; exists t.
    by rewrite -hya -hv.
  + have hn : (n < q)%nat := leq_trans hs hq.
    pose t : 'I_q := Ordinal hn.
    have hv : v = us t.
    { rewrite he (pack_tape_direct p q us vs t) in htz; by case: htz. }
    apply/orP; right; apply/existsP; exists t; apply/andP; split.
    * have hzclass := hc.1 z; rewrite hoz /= in hzclass.
      by rewrite /pulled_set inE -hzclass.
    * by rewrite -hya -hv.
Qed.

Lemma pulled_subset_certificate p q h (B : {set 'I_q}) :
  (get_heap h itsr_count_loc <= p)%nat -> pull_history h ->
  B \subset pulled_set q h ->
  exists tau : {ffun itsr_set_type [the finType of 'I_q] B -> 'I_p},
  injective tau /\ pull_certificate (itsr_set_type [the finType of 'I_q] B)
    (fun i => nat_of_ord (sval i)) (fun i => nat_of_ord (tau i))
    (get_heap h pulls_loc).
Proof.
move=> hp [hb hu] /subsetP hB.
have hex (i : itsr_set_type [the finType of 'I_q] B) :
    exists t : 'I_p,
    getm (get_heap h pulls_loc) (nat_of_ord (sval i)) == Some (nat_of_ord t).
{ have hi := hB _ (valP i); rewrite /pulled_set inE in hi.
  case he: (getm (get_heap h pulls_loc) (nat_of_ord (sval i))) hi=>[t|] // _.
  have ht : (t < p)%nat := leq_trans (hb _ _ he) hp.
  by exists (Ordinal ht). }
pose tau := [ffun i => xchoose (hex i)].
have ht (i : itsr_set_type [the finType of 'I_q] B) :
    getm (get_heap h pulls_loc) (nat_of_ord (sval i)) = Some (nat_of_ord (tau i)).
{ rewrite /tau ffunE; exact: (eqP (xchooseP (hex i))). }
exists tau; split.
- move=>i j hij; apply/val_inj/val_inj.
  apply: (hu _ _ (nat_of_ord (tau i)) (ht i)).
  by rewrite hij; exact: ht.
- apply/forallP=>i; apply/eqP; exact: ht.
Qed.

Lemma terminal_finite_witness p q us vs h :
  run_state shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p q
    (pack_tape p q us vs) h ->
  get_heap h won_loc -> exists a : 'I_q,
  itsr_fields_covered p setT (itsr_fields (us a)) (itsr_full_fields p vs) \/
  exists B W
    (s : {ffun itsr_set_type [the finType of 'I_10] W ->
      itsr_set_type [the finType of 'I_q] B})
    (tau : {ffun itsr_set_type [the finType of 'I_q] B -> 'I_p}),
  [/\ (0 < #|B| <= minn 10 (minn q.-1 p))%nat, a \notin B,
    (#|B| <= #|W|)%nat & itsr_surjective _ _ s] /\
  injective tau /\
  pull_certificate (itsr_set_type [the finType of 'I_q] B)
    (fun i => nat_of_ord (sval i)) (fun i => nat_of_ord (tau i))
    (get_heap h pulls_loc) /\
  itsr_field_witness q p a B W (itsr_extend q a B W s)
    (itsr_full_fields q us, itsr_full_fields p vs).
Proof.
move=> hr hw.
have [a [ha hc]] := terminal_mixed_coverage p q us vs h hr hw.
exists a.
have hm j :
    ([exists i, itsr_field_match (itsr_full_fields q us a)
      (itsr_full_fields p vs i) j] ||
    [exists i, (i \in pulled_set q h) && itsr_field_match
      (itsr_full_fields q us a) (itsr_full_fields q us i) j])%bool.
{ apply/orP; have /orP [/existsP [i hi]|/existsP [i hi]] := hc j.
  - left; apply/existsP; exists i; by rewrite /itsr_full_fields !ffunE.
  - right; apply/existsP; exists i; by rewrite /itsr_full_fields !ffunE. }
have [he|[B [W [s [[hb hsub hBW hs] hwit]]]]] :=
  itsr_finite_witness q p (itsr_full_fields q us) (itsr_full_fields p vs)
    (pulled_set q h) a ha hm.
- left; by move: he; rewrite /itsr_full_fields ffunE.
- right.
  have [_ [_ [hp hq]]] := frozen_origins _ p q h hr.1.
  have [tau [hti ht]] := pulled_subset_certificate p q h B hp hr.2.2.1 hsub.
  have haB : a \notin B.
  { apply/negP=>hai; have := subsetP hsub a hai; by rewrite (negbTE ha). }
  have hB10 : (#|B| <= 10)%nat.
  { apply: leq_trans hBW _; have hh := max_card W; by rewrite card_ord in hh. }
  have hBq : (#|B| <= q.-1)%nat.
  { have hBa : B \subset ~: [set a].
    { apply/subsetP=>i hi; rewrite !inE; apply/negP=>/eqP he.
      by move: hi; rewrite he (negbTE haB). }
    have hh := subset_leq_card hBa; by rewrite cardsC1 card_ord in hh. }
  have hBp : (#|B| <= p)%nat.
  { have hh := leq_card tau hti; by rewrite itsr_set_type_card card_ord in hh. }
  exists B,W,s,tau; split; last by split=>//; split.
  constructor=>//; by rewrite hb /= !leq_min hB10 hBq hBp.
Qed.
