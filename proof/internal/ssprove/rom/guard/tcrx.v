(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.tcrx

    TCRX protocol guards for both random-oracle worlds. Hash exhaustion
    is independent of the bit, and EVAL excludes the entire target class. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle tcrx.

Import PackageNotation games.tcrx tcrx_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T).

Lemma tcrx_rom_query_class_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  ~~ C t ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hc.
simplify_linking.
by rewrite (negbTE hc).
Qed.

Lemma tcrx_rom_query_phase_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  get_heap h tcrx_rev_loc = true ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev.
simplify_linking.
case: (C t) => //=.
by rewrite Pr_code_get hrev /=.
Qed.

Lemma tcrx_rom_query_budget_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  get_heap h tcrx_rev_loc = false ->
  (p <= size (get_heap h (tcrx_tws_loc T)))%nat ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev hbudget.
simplify_linking.
case: (C t) => //=.
by rewrite Pr_code_get hrev /= Pr_code_get ltnNge hbudget /=.
Qed.

Lemma tcrx_rom_query_duplicate_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  get_heap h tcrx_rev_loc = false ->
  t \in get_heap h (tcrx_tws_loc T) ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hrev hdup.
simplify_linking.
case: (C t) => //=.
rewrite Pr_code_get hrev /= Pr_code_get hdup /=.
by case: (_ < p)%nat.
Qed.

Lemma tcrx_rom_eval_class_abort (b : bool) (p q : nat)
    (t : th_T T) (m : th_M T) (h : heap) :
  C t ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hc.
simplify_linking.
by rewrite hc /=.
Qed.

Lemma tcrx_rom_hash_budget_abort (b : bool) (p q : nat)
    (x : hash_input T) (h : heap) :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h.
Proof.
move=> hbudget.
simplify_linking.
rewrite /rom_charge Pr_code_get ltnNge hbudget /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma tcrx_rom_query_zero_budget (q : nat)
    (t : th_T T) (m : th_M T) (answer : bool) :
  AdvOf (TCRX_rom T C partner 0 q)
    (guard_calls (XQUERY, (th_T T × th_M T, th_N T)) (t, m) 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
case: (C t) => //=.
Qed.

Lemma tcrx_rom_hash_zero_budget (p : nat)
    (x : hash_input T) (answer : bool) :
  AdvOf (TCRX_rom T C partner p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq.
simplify_linking.
by rewrite /rom_charge !Pr_code_get /=.
Qed.

Lemma tcrx_rom_hash_bit_independent (p q n : nat)
    (x : hash_input T) (answer : bool) :
  AdvOf (TCRX_rom T C partner p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Lemma tcrx_rom_query_partner_abort b p q (t : th_T T) (m : th_M T) h :
  get_heap h tcrx_rev_loc = false ->
  partner t \in get_heap h (tcrx_tws_loc T) ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hr ht.
simplify_linking.
case: (C t) => //=.
rewrite Pr_code_get hr /= Pr_code_get ht /=.
case: (_ < p)%nat => //=.
by case: (t \notin get_heap h (tcrx_tws_loc T)).
Qed.

Lemma tcrx_rom_check_phase_abort b p q j (t : th_T T) (m : th_M T) h :
  get_heap h tcrx_rev_loc = false ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XCHECK, ('nat × (th_T T × th_M T), 'bool)) (j, (t, m))) h =
  Pr_code fail h.
Proof.
move=> hr.
simplify_linking.
by rewrite Pr_code_get hr /=.
Qed.

Lemma tcrx_rom_check_seed_abort b p q j (t : th_T T) (m : th_M T) h :
  get_heap h tcrx_rev_loc = true ->
  get_heap h (tcrx_pp_loc T) = None ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XCHECK, ('nat × (th_T T × th_M T), 'bool)) (j, (t, m))) h =
  Pr_code fail h.
Proof.
move=> hr hp.
simplify_linking.
by rewrite Pr_code_get hr /= Pr_code_get hp /=.
Qed.

Lemma tcrx_rom_check_budget_abort b p q j pp (t t0 : th_T T)
    (m m0 : th_M T) h :
  get_heap h tcrx_rev_loc = true ->
  get_heap h (tcrx_pp_loc T) = Some pp ->
  getm (get_heap h (tcrx_tgts_loc T)) j = Some (t0, m0) ->
  C t && ((t == t0) || (t == partner t0)) && (m != m0) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (TCRX_rom T C partner p q b)
    (XCHECK, ('nat × (th_T T × th_M T), 'bool)) (j, (t, m))) h =
  Pr_code fail h.
Proof.
move=> hr hp ht he hq.
simplify_linking.
rewrite Pr_code_get hr /= Pr_code_get hp /= Pr_code_get ht he.
rewrite /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

End Guards.
