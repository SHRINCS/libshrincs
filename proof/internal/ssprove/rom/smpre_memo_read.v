(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_memo_read

    Coupled seed, table, and counter operations preserve the target
    memoization invariant. A table read also establishes its own entry. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smud smpre smpre_cached smpre_memo_state.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section MemoRead.
Context (T : thf).

Lemma r_memo_seed :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄ smpre_rom.pre_get_pp T ≈ smud_rom.get_pp T
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 /\
      get_heap h0 (smpre.pre_pp_loc T) = Some x ⦄.
Proof.
rewrite /smpre_rom.pre_get_pp /smud_rom.get_pp.
refine (r_get_remember_lhs (smpre.pre_pp_loc T) _ _ (memo_inv T) _ _).
move=> p0.
eapply r_get_remember_rhs => p1.
apply rpre_hypothesis_rule => h0 h1 [[hi hp0] hp1].
have he : p0 = p1 by rewrite -hp0 -hp1; exact: memo_pp hi.
subst p1.
eapply rpre_weaken_rule with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1);
  last by [].
case: p0 hp0 hp1 => [pp|] hp0 hp1.
- apply r_ret; by move=> s0 s1 [-> ->].
- eapply r_scheme_bind; first exact: prog_valid.
  move=> pp.
  eapply r_put_lhs with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1).
  apply r_put_rhs; apply r_ret.
  move=> s0 s1 [s1' [[s0' [[-> ->] ->]] ->]].
  split; first by [].
  split; last exact: get_set_heap_eq.
  apply: memo_set_seed hi _; by left.
Qed.

Lemma r_memo_read_frame (P : precond)
    (hP : forall h0 h1 tab, P (h0,h1) ->
      (forall z y, getm (get_heap h0 (smpre_rom.pre_map_loc T)) z = Some y ->
        getm tab z = Some y) ->
      P (set_heap h0 (smpre_rom.pre_map_loc T) tab,
         set_heap h1 (smud_rom.map_loc T) tab)) z :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 /\ P (h0,h1) ⦄ smpre_rom.pre_read T z ≈ smud_rom.read_hash T z
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ (memo_state T h0 h1 /\ P (h0,h1)) /\
      getm (get_heap h0 (smpre_rom.pre_map_loc T)) z = Some x ⦄.
Proof.
rewrite /smpre_rom.pre_read /smud_rom.read_hash /rom_read.
refine (r_get_remember_lhs (smpre_rom.pre_map_loc T) _ _ (memo_inv T ⋊ P) _ _).
move=> tab0.
eapply r_get_remember_rhs => tab1.
apply rpre_hypothesis_rule => h0 h1 [[[hi hpf] ht0] ht1].
change (get_heap h0 (smpre_rom.pre_map_loc T) = tab0) in ht0.
change (get_heap h1 (smud_rom.map_loc T) = tab1) in ht1.
have he : tab0 = tab1 by rewrite -ht0 -ht1; exact: memo_map hi.
rewrite -he.
eapply rpre_weaken_rule with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1);
  last by [].
case hz: (getm tab0 z) => [y|].
- apply r_ret; move=> s0 s1 [-> ->].
  split; first by [].
  split; first by split.
  change (getm (get_heap h0 (smpre_rom.pre_map_loc T)) z = Some y).
  by rewrite ht0.
- eapply r_scheme_bind; first exact: prog_valid.
  move=> y.
  eapply r_put_lhs with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1).
  apply r_put_rhs; apply r_ret.
  move=> s0 s1 [s1' [[s0' [[-> ->] ->]] ->]].
  split; first by [].
  split; last by rewrite get_set_heap_eq setmE eqxx.
  have hext z' y' : getm (get_heap h0 (smpre_rom.pre_map_loc T)) z' = Some y' ->
      getm (setm tab0 z y) z' = Some y'.
  { rewrite ht0 setmE.
    case: (z' =P z) => [->|hn]; last by [].
    by rewrite hz. }
  split; first exact: memo_set_table hi hext.
  exact: hP hpf hext.
Qed.

Lemma r_memo_charge_frame (P : precond)
    (hP : forall h0 h1 n, P (h0,h1) ->
      P (set_heap h0 smpre_rom.pre_count_loc n,
         set_heap h1 smud_rom.count_loc n)) q :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 /\ P (h0,h1) ⦄ smpre_rom.pre_charge q ≈ rom_charge 4001 q
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ (memo_state T h0 h1 /\ P (h0,h1)) ⦄.
Proof.
rewrite /smpre_rom.pre_charge /rom_charge.
refine (r_get_remember_lhs smpre_rom.pre_count_loc _ _ (memo_inv T ⋊ P) _ _).
move=> n0.
eapply r_get_remember_rhs => n1.
apply rpre_hypothesis_rule => h0 h1 [[[hi hpf] hn0] hn1].
have he : n0 = n1 by rewrite -hn0 -hn1; exact: memo_count hi.
subst n1.
eapply rpre_weaken_rule with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1);
  last by [].
ssprove_sync => hn.
eapply r_put_lhs with (pre := fun '(s0,s1) => s0 = h0 /\ s1 = h1).
apply r_put_rhs; apply r_ret.
move=> s0 s1 [s1' [[s0' [[-> ->] ->]] ->]].
split; first by [].
split; first exact: memo_set_count hi.
exact: hP hpf.
Qed.

Lemma r_memo_read z :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄
    smpre_rom.pre_read T z ≈ smud_rom.read_hash T z
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 ⦄.
Proof.
eapply rpre_weaken_rule with (pre := fun '(h0,h1) => memo_state T h0 h1 /\ True); last by move=> h0 h1 hi.
eapply rpost_weaken_rule; first exact: (r_memo_read_frame (fun _ => True) (fun _ _ _ _ _ => I) z).
by move=> [x h0] [y h1] [he [[hi _] _]].
Qed.

Lemma r_memo_charge q :
  ⊢ ⦃ fun '(h0,h1) => memo_state T h0 h1 ⦄
    smpre_rom.pre_charge q ≈ rom_charge 4001 q
  ⦃ fun '(x,h0) '(y,h1) => x = y /\ memo_state T h0 h1 ⦄.
Proof.
eapply rpre_weaken_rule with (pre := fun '(h0,h1) => memo_state T h0 h1 /\ True); last by move=> h0 h1 hi.
eapply rpost_weaken_rule; first exact: (r_memo_charge_frame (fun _ => True) (fun _ _ _ _ => I) q).
by move=> [x h0] [y h1] [he [hi _]].
Qed.

End MemoRead.

Lemma memo_r_pr_code_lhs {A B : choiceType} (pre : precond)
    (post : postcond A B) (c0 c0' : raw_code A) (c1 : raw_code B) :
  (forall h0 h1, pre (h0,h1) -> Pr_code c0 h0 = Pr_code c0' h0) ->
  ⊢ ⦃ pre ⦄ c0' ≈ c1 ⦃ post ⦄ ->
  ⊢ ⦃ pre ⦄ c0 ≈ c1 ⦃ post ⦄.
Proof.
move=> he hr.
apply rsymmetry.
eapply r_pr_code_rhs.
- move=> h0 h1 hp; exact: he hp.
- apply rsymmetry.
  eapply rpre_weaken_rule; first eapply rpost_weaken_rule; first exact: hr.
  + by move=> [x h0] [y h1].
  + by move=> h0 h1.
Qed.
