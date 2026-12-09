(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_deferral

    The seed can be deferred until GETPP, including when the adversary aborts. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant
  smtcr_sticky smtcr_semantics smtcr_seed_kernel
  grind grind_shadow grind_search
  completion completed_invariant completed_kernel.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow.
#[local] Open Scope package_scope.

Section Deferral.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).

Definition phase_locations := [fmap tcr_pp_loc T; stcrp_option.stcr_option_tgts_loc T Mb; tcr_tws_loc T;
  map_loc T; count_loc; row_loc T; seeds_loc T; targets_loc T Mb; owners_loc T Mb; hit_loc].

Lemma phase_read_valid x : ValidCode phase_locations [interface] (read_hash T x).
Proof. rewrite /read_hash /rom_read /phase_locations /map_loc; ssprove_valid. Qed.
Lemma phase_seed_valid : ValidCode phase_locations [interface] (get_pp T).
Proof. rewrite /get_pp /phase_locations; ssprove_valid. Qed.
Lemma phase_mark_valid x y : ValidCode phase_locations [interface] (mark T Mb decode x y).
Proof. rewrite /mark /phase_locations; ssprove_valid. Qed.
Lemma phase_charge_valid q : ValidCode phase_locations [interface] (rom_charge 4101 q).
Proof. rewrite /rom_charge /phase_locations /count_loc; ssprove_valid. Qed.

Lemma phase_after {A : choiceType} (c : raw_code A)
    (vc : ValidCode phase_locations [interface] c) h :
  get_heap h tcr_rev_loc = true ->
  (\dlet_(s <- defer_seed T h) completed_run c s) =
  lift_heap (defer_seed T) (completed_run c h).
Proof.
apply: (defer_after_valid T phase_locations _ c vc h).
move=> l hl; fmap_invert hl; by [].
Qed.

Lemma defer_search prp t m cs h :
  (\dlet_(s <- defer_seed T h)
    completed_run (search T Mb C enc prp false t m cs) s) =
  lift_heap (defer_seed T)
    (completed_run (search T Mb C enc prp false t m cs) h).
Proof.
eapply defer_frame with (L := [fmap row_loc T]).
- move=> l hl; fmap_invert hl; by [].
- apply: grind_scan.search_valid => x.
  rewrite /read_row; ssprove_valid.
Qed.

Lemma defer_query prp cap p h t m :
  (\dlet_(s <- defer_seed T h)
    completed_run (query_body T Mb C anchor enc prp cap p false t m) s) =
  lift_heap (defer_seed T)
    (completed_run (query_body T Mb C anchor enc prp cap p false t m) h).
Proof.
rewrite /query_body.
apply: completed_kernel_assert.
apply: completed_kernel_get; first by apply: defer_get.
move=> r s.
apply: completed_kernel_assert.
apply: completed_kernel_get; first by apply: defer_get.
move=> tws s'.
apply: completed_kernel_assert.
apply: completed_kernel_assert.
apply: completed_kernel_put; first by apply: defer_put.
apply: completed_kernel_get; first by apply: defer_get.
move=> owners s''.
apply: completed_kernel_put; first by apply: defer_put.
cbn [bind].
apply: completed_kernel_bind; first exact: defer_search.
move=> [[y i]|] s'''; last by rewrite /lift_heap /= dlet_unit_ext dmarginE.
apply: completed_kernel_get; first by apply: defer_get.
move=> tgts s''''.
apply: completed_kernel_put; first by apply: defer_put.
apply: completed_kernel_get; first by apply: defer_get.
move=> targets s'''''.
apply: completed_kernel_put; first by apply: defer_put.
by rewrite /lift_heap /= dlet_unit_ext dmarginE.
Qed.

Definition eval_after t m : raw_code (th_N T) :=
  pp ← get_pp T ;; read_hash T ((pp, t), m).

Lemma eval_after_valid t m : ValidCode phase_locations [interface] (eval_after t m).
Proof.
rewrite /eval_after; ssprove_valid.
- exact: phase_seed_valid.
- exact: phase_read_valid.
Qed.

Lemma defer_eval h t m :
  (\dlet_(s <- defer_seed T h) completed_run
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then eval_after t m else read_row T false (t, m)) s) =
  lift_heap (defer_seed T) (completed_run
    (#assert ~~ (C t) ;; r ← get tcr_rev_loc ;;
      if r then eval_after t m else read_row T false (t, m)) h).
Proof.
apply: completed_kernel_assert.
apply: defer_branch.
- move=> s hr; exact: (phase_after _ (eval_after_valid t m) s hr).
- move=> s hr; exact: defer_row.
Qed.

Definition hash_after r x : raw_code (th_N T) :=
  ss ← get (seeds_loc T) ;;
  #put (seeds_loc T) := (if r then ss else x.1.1 :: ss) ;;
  y ← read_hash T x ;; (if r then mark T Mb decode x y else ret tt) ;; ret y.

Lemma hash_after_valid r x : ValidCode phase_locations [interface] (hash_after r x).
Proof.
rewrite /hash_after /phase_locations; ssprove_valid.
- exact: phase_read_valid.
- exact: phase_mark_valid.
Qed.

Lemma defer_hash q h x :
  (\dlet_(s <- defer_seed T h) completed_run (hash_body T Mb decode q x) s) =
  lift_heap (defer_seed T) (completed_run (hash_body T Mb decode q x) h).
Proof.
rewrite /hash_body.
apply: completed_kernel_bind; first exact: defer_charge.
move=> u s.
change ((\dlet_(s' <- defer_seed T s) completed_run
  (r ← get tcr_rev_loc ;; hash_after r x) s') =
  lift_heap (defer_seed T) (completed_run (r ← get tcr_rev_loc ;; hash_after r x) s)).
have he : (r ← get tcr_rev_loc ;; hash_after r x) =
    (r ← get tcr_rev_loc ;; if r then hash_after true x else hash_after false x).
{ congr (getr tcr_rev_loc _); apply functional_extensionality => r; by case: r. }
rewrite he.
apply: defer_branch.
- move=> s' hr; exact: (phase_after _ (hash_after_valid true x) s' hr).
- move=> s' hr.
  rewrite /hash_after.
  apply: completed_kernel_get; first by apply: defer_get.
  move=> ss s''.
  apply: completed_kernel_put; first by apply: defer_put.
  rewrite bind_ret.
  exact: defer_read.
Qed.

Definition check_after q (b : bool) j (m : Mb) ctr : raw_code 'bool :=
  pp ← getSome (tcr_pp_loc T) ;;
  tgts ← get (stcrp_option.stcr_option_tgts_loc T Mb) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, (m0, i0)) =>
      let target := enc t0 m0 i0 in
      let candidate := enc t0 m ctr in
      if C target.1 && C candidate.1 && (m != m0) then
        rom_charge 4101 q ;;
        y ← read_hash T ((pp, candidate.1), candidate.2) ;;
        mark T Mb decode ((pp, candidate.1), candidate.2) y ;;
        y0 ← read_hash T ((pp, target.1), target.2) ;;
        ret (if b then y == y0 else false)
      else ret false
  end.

Lemma check_after_valid q b j m ctr :
  ValidCode phase_locations [interface] (check_after q b j m ctr).
Proof.
rewrite /check_after /phase_locations; ssprove_valid.
all: first [exact: phase_charge_valid | exact: phase_seed_valid |
  exact: phase_read_valid | exact: phase_mark_valid].
Qed.

Lemma defer_check q b h j m ctr :
  (\dlet_(s <- defer_seed T h) completed_run (check_body T Mb decode C enc q b j m ctr) s) =
  lift_heap (defer_seed T) (completed_run (check_body T Mb decode C enc q b j m ctr) h).
Proof.
rewrite /check_body.
cbn [completed_run].
transitivity (\dlet_(s <- defer_seed T h)
  if get_heap h tcr_rev_loc then completed_run (check_after q b j m ctr) s
  else dunit (None, s)).
- apply: distr_ext => z.
  apply: eq_in_dlet => // s hs z'.
  rewrite completed_assert (defer_get T h tcr_rev_loc erefl s hs).
  by case: (get_heap h tcr_rev_loc).
- rewrite completed_assert.
  case hr: (get_heap h tcr_rev_loc).
  + exact: (phase_after _ (check_after_valid q b j m ctr) h hr).
  + by rewrite /lift_heap dlet_unit_ext dmarginE.
Qed.

Context (hPP : LosslessCode (th_dPP T)).

Lemma defer_reveal h :
  (get_heap h tcr_rev_loc = false -> get_heap h (tcr_pp_loc T) = None) ->
  (\dlet_(s <- defer_seed T h) completed_run
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp) s) =
  lift_heap (defer_seed T) (completed_run
    (pp ← get_pp T ;; flush T false pp ;; #put tcr_rev_loc := true ;; ret pp) h).
Proof.
move=> hp.
case hr: (get_heap h tcr_rev_loc).
- apply: (defer_after T _ h hr).
  move=> out; rewrite (shadow_reveal_run T hPP).
  case: (get_heap h (tcr_pp_loc T)) => [pp|].
  + move=> /in_dunit -> /=; by rewrite /reveal_heap get_set_heap_eq.
  + move=> /dinsupp_dlet [pp hpp ho].
    move: ho; rewrite -in_dinsupp => /in_dunit -> /=.
    by rewrite /reveal_heap get_set_heap_eq.
- rewrite /defer_seed hr dlet_dmargin_ext (shadow_reveal_run T hPP) (hp hr).
  rewrite /lift_heap dlet_dlet_ext.
  apply: eq_dlet => pp.
  rewrite (shadow_reveal_run T hPP) get_set_heap_eq dlet_unit_ext /=.
  rewrite /defer_seed /reveal_heap get_set_heap_eq dmarginE dlet_unit_ext.
  by [].
Qed.

Lemma defer_oracle prp cap p q b o x h : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  (get_heap h tcr_rev_loc = false -> get_heap h (tcr_pp_loc T) = None) ->
  (\dlet_(s <- defer_seed T h)
    completed_run (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x) s) =
  lift_heap (defer_seed T)
    (completed_run (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x) h).
Proof.
move=> ho hp; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: defer_query.
- case: x; exact: defer_reveal.
- case: x => j [m ctr]; exact: defer_check.
- case: x => t m; exact: defer_eval.
- exact: defer_hash.
Qed.

End Deferral.
