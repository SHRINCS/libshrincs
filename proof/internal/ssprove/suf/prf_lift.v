(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.prf_lift

    Shared simulation rules for the logged PRF games. Each existing
    invariant already synchronizes the extra log because its location
    lies outside the private state. Only the public key projection of the
    two signing states is needed by the terminal checker. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.shrincs Require Import prf.experiment.
From Shrincs.internal.ssprove.suf Require Import games prf_games.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** Enlarging the package supports only restricts the adversary's
    permitted reads and writes. The heap relation itself is unchanged. *)
Lemma shrincs_logged_invariant L0 L1 L0' L1' inv :
  Invariant L0 L1 inv ->
  (forall n, n \notin domm L0' -> n \notin domm L0) ->
  (forall n, n \notin domm L1' -> n \notin domm L1) ->
  Invariant L0' L1' inv.
Proof.
  move=> [hi he] h0 h1.
  split; last exact he.
  move=> s0 s1.
  case: (hi s0 s1) => hr hw.
  split.
  - move=> hs l hl hr'.
    exact: hr hs l (h0 _ hl) (h1 _ hr').
  - move=> hs l v hl hr'.
    exact: hw hs l v (h0 _ hl) (h1 _ hr').
Qed.

Lemma shrincs_logged_outside L n :
  n \notin domm (shrincs_logged_locations L) -> n \notin domm L.
Proof. by rewrite /shrincs_logged_locations domm_union in_fsetU negb_or => /andP []. Qed.

Lemma shrincs_logged_outside_link L P n :
  n \notin domm (unionm (shrincs_logged_locations L) P) ->
  n \notin domm (unionm L P).
Proof.
  rewrite 2!domm_union 2!in_fsetU 2!negb_or.
  by move=> /andP [/shrincs_logged_outside hl hr]; rewrite hl hr.
Qed.

Definition shrincs_logged_common_locations : Locations :=
  [fmap path_rom.ps_done_loc; shrincs_prf_log_loc; shrincs_prf_rom_loc;
    shrincs_returned_loc].

Definition shrincs_logged_common (inv : precond) : Prop :=
  (forall l, fhas shrincs_logged_common_locations l -> get_pre_cond l inv) /\
  (forall l v, fhas shrincs_logged_common_locations l -> put_pre_cond l v inv).

(* In each EU simulation, the heap-ignore component synchronizes the
   four reads. Its put rule preserves the remaining private relation. *)
Ltac shrincs_logged_common_by put_rule :=
  let hl := fresh "hl" in
  let hi := fresh "hi" in
  split;
  [ intros l hl s0 s1 [hi _]; apply hi; fmap_invert hl; fmap_solve
  | intros l v hl; apply put_rule; fmap_invert hl; reflexivity ].

Lemma shrincs_logged_tail_valid accept candidate pk :
  ValidCode shrincs_logged_common_locations [interface]
    (shrincs_logged_tail accept candidate pk).
Proof.
  rewrite /shrincs_logged_tail /path_rom.optional_lookup /path_rom.shared_lookup.
  ssprove_valid.
Qed.

Lemma shrincs_record_common_valid cm answer :
  ValidCode shrincs_logged_common_locations [interface]
    (record_return (shrincs_rom_scheme false) cm answer).
Proof. rewrite /record_return; ssprove_valid. Qed.

Lemma shrincs_record_link cm answer p :
  code_link (record_return (shrincs_rom_scheme false) cm answer) p =
    record_return (shrincs_rom_scheme false) cm answer.
Proof. exact: code_link_scheme (shrincs_record_common_valid cm answer). Qed.

Lemma shrincs_logged_sign_link (c : raw_code ('option shrincs_signature)) cm p :
  code_link (answer ← c ;; record_return (shrincs_rom_scheme false) cm answer) p =
    (answer ← code_link c p ;; record_return (shrincs_rom_scheme false) cm answer).
Proof.
  rewrite code_link_bind.
  congr (bind _ _).
  apply: functional_extensionality => answer.
  exact: shrincs_record_link.
Qed.

Lemma shrincs_logged_forge_link accept route bit candidate p :
  code_link (shrincs_logged_forge accept route bit candidate) p =
    shrincs_logged_forge accept route bit candidate.
Proof. exact: code_link_scheme (shrincs_logged_forge_valid accept route bit candidate). Qed.

(** The original signing simulation supplies equal optional answers.
    Recording both of them therefore preserves the very same invariant. *)
Lemma r_shrincs_logged_sign inv cm (c0 c1 : raw_code ('option shrincs_signature)) :
  shrincs_logged_common inv ->
  (⊢ ⦃ fun '(s0,s1) => inv (s0,s1) ⦄ c0 ≈ c1
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ inv (s0,s1) ⦄) ->
  ⊢ ⦃ fun '(s0,s1) => inv (s0,s1) ⦄
    (y ← c0 ;; record_return (shrincs_rom_scheme false) cm y) ≈
    (y ← c1 ;; record_return (shrincs_rom_scheme false) cm y)
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ inv (s0,s1) ⦄.
Proof.
  move=> [hr hw] hc.
  eapply r_bind; first exact hc.
  move=> y0 y1.
  eapply (r_fact (y0 = y1) (fun '(s0,s1) => y0 = y1 /\ inv (s0,s1)));
    first by move=> s0 s1 [he _].
  move=> ->.
  eapply rpre_weaken_rule.
  - exact: (r_reflexivity_alt inv _ (shrincs_record_common_valid cm y1) hr hw).
  - by move=> s0 s1 [_ hi].
Qed.

Definition shrincs_prf_pk (st : shrincs_prf_state) := st.2.2.1.

(** The two games may store different secret state types. Reading either
    side must yield the same optional public key. *)
Lemma r_shrincs_logged_check (inv : precond) (T : choice_type)
    (id : nat) (pk : T -> bytes 48) accept candidate :
  shrincs_logged_common inv ->
  (forall s0 s1, inv (s0,s1) ->
    omap pk (get_heap s0 (mkloc id (None : option T))) =
    omap shrincs_prf_pk (get_heap s1 shrincs_prf_st_loc)) ->
  ⊢ ⦃ fun '(s0,s1) => inv (s0,s1) ⦄
    (st ← getSome (mkloc id (None : option T)) ;;
     shrincs_logged_tail accept candidate (pk st)) ≈
    shrincs_logged_check accept candidate
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ inv (s0,s1) ⦄.
Proof.
  move=> [hr hw] hp.
  rewrite /shrincs_logged_check /getSome.
  cbn [bind].
  eapply r_get_remember_lhs => p.
  eapply r_get_remember_rhs => t.
  eapply (r_fact (omap pk p = omap shrincs_prf_pk t)).
  { move=> s0 s1 [[hi h0] h1].
    by rewrite -h0 -h1 (hp s0 s1 hi). }
  move=> he.
  eapply rpre_weaken_rule with (pre := fun '(s0,s1) => inv (s0,s1));
    last by move=> s0 s1 [[hi _] _].
  case: p t he => [s|] [s'|] he; try discriminate.
  - have hpk : pk s = s'.2.2.1 by case: he.
    cbn [assertD bind].
    rewrite hpk.
    exact: (r_reflexivity_alt inv _ (shrincs_logged_tail_valid _ _ _) hr hw).
  - apply r_assertD; first by [].
    by move=> h; discriminate.
Qed.

Lemma r_shrincs_logged_forge (inv : precond) accept bit candidate :
  shrincs_logged_common inv ->
  (forall s0 s1, inv (s0,s1) ->
    omap shrincs_prf_pk (get_heap s0 shrincs_prf_st_loc) =
    omap shrincs_prf_pk (get_heap s1 shrincs_prf_st_loc)) ->
  ⊢ ⦃ fun '(s0,s1) => inv (s0,s1) ⦄
    shrincs_logged_forge accept None bit candidate ≈
    shrincs_logged_forge accept None bit candidate
    ⦃ fun '(y0,s0) '(y1,s1) => y0 = y1 /\ inv (s0,s1) ⦄.
Proof.
  move=> hc hp.
  rewrite /shrincs_logged_forge.
  eapply r_bind.
  - exact: (r_shrincs_logged_check inv shrincs_prf_state shrincs_prf_st_loc.1
      shrincs_prf_pk accept candidate hc hp).
  - move=> y0 y1.
    apply r_ret.
    by move=> s0 s1 [-> hi].
Qed.
