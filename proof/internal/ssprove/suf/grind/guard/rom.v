(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.guard.rom

    HASH and every evaluating SCHECK abort on exhausted quota on both
    bits. An aliased encoding does no evaluation and spends no quota. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.
From Shrincs.internal.ssprove.suf.grind Require Import experiment.

Import PackageNotation smtcr stcrp_option stcrp_option_rom
  stcrp_option_strong_rom.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Guards.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap : nat).

Lemma stcrp_option_strong_rom_query_class_abort b p q t m h :
  ~~ C t ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hc; simplify_linking.
by rewrite /query_body (negbTE hc).
Qed.

Lemma stcrp_option_strong_rom_query_phase_abort b p q t m h :
  get_heap h tcr_rev_loc = true ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hr; simplify_linking.
rewrite /query_body.
case: (C t) => //=.
by rewrite Pr_code_get hr /=.
Qed.

Lemma stcrp_option_strong_rom_query_budget_abort b p q t m h :
  get_heap h tcr_rev_loc = false ->
  (p <= size (get_heap h (tcr_tws_loc T)))%nat ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hr hq; simplify_linking.
rewrite /query_body.
case: (C t) => //=.
by rewrite Pr_code_get hr /= Pr_code_get ltnNge hq /=.
Qed.

Lemma stcrp_option_strong_rom_query_duplicate_abort b p q t m h :
  get_heap h tcr_rev_loc = false ->
  anchor t \in get_heap h (tcr_tws_loc T) ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat))) (t, m)) h = Pr_code fail h.
Proof.
move=> hr ht; simplify_linking.
rewrite /query_body.
case: (C t) => //=.
rewrite Pr_code_get hr /= Pr_code_get ht /=.
by case: (_ < p)%nat.
Qed.

Lemma stcrp_option_strong_rom_hash_budget_abort b p q x h :
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (HASH, (hash_input T, th_N T)) x) h = Pr_code fail h.
Proof.
move=> hq; simplify_linking.
rewrite /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma stcrp_option_strong_rom_check_phase_abort b p q j m ctr h :
  get_heap h tcr_rev_loc = false ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h.
Proof.
move=> hr; simplify_linking.
by rewrite /check_body Pr_code_get hr /=.
Qed.

Lemma stcrp_option_strong_rom_check_seed_abort b p q j m ctr h :
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = None ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h.
Proof.
move=> hr hp; simplify_linking.
by rewrite /check_body Pr_code_get hr /= Pr_code_get hp /=.
Qed.

Lemma stcrp_option_strong_rom_check_budget_abort b p q j pp t m m0 ctr i0 h :
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h = Pr_code fail h.
Proof.
move=> hr hp ht he hq; simplify_linking.
rewrite /check_body Pr_code_get hr /= Pr_code_get hp /= Pr_code_get ht he.
rewrite /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma stcrp_option_strong_rom_eval_class_abort b p q t m h :
  C t ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h = Pr_code fail h.
Proof.
move=> hc; simplify_linking.
by rewrite hc /=.
Qed.

Lemma stcrp_option_strong_rom_query_zero_budget q t m (answer : bool) :
  AdvOf (STCRP_option_strong_rom T C Mb anchor enc prp cap 0 q)
    (guard_calls (SQUERY, (th_T T × Mb, 'option (th_N T × 'nat)))
      (t, m) 1 answer) = 0%R.
Proof.
apply: guard_adv_eq; simplify_linking.
rewrite /query_body.
by case: (C t).
Qed.

Lemma stcrp_option_strong_rom_hash_zero_budget p x (answer : bool) :
  AdvOf (STCRP_option_strong_rom T C Mb anchor enc prp cap p 0)
    (guard_calls (HASH, (hash_input T, th_N T)) x 1 answer) = 0%R.
Proof.
apply: guard_adv_eq; simplify_linking.
by rewrite /rom_charge !Pr_code_get /=.
Qed.

Lemma stcrp_option_strong_rom_hash_bit_independent p q n x (answer : bool) :
  AdvOf (STCRP_option_strong_rom T C Mb anchor enc prp cap p q)
    (guard_calls (HASH, (hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq; simplify_linking.
reflexivity.
Qed.

Lemma stcrp_option_strong_rom_check_alias b p q j t m0 i0 m ctr pp h :
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  enc t m ctr = enc t m0 i0 ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret false) h.
Proof.
move=> hr hp ht he; simplify_linking.
rewrite /check_body Pr_code_get hr /= Pr_code_get hp /= Pr_code_get ht.
by rewrite he eqxx andbF.
Qed.

Lemma stcrp_option_strong_rom_check_cached_collision
    b p q j t m0 i0 m ctr pp h y :
  get_heap h tcr_rev_loc = true ->
  get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0) ->
  (get_heap h count_loc < q)%nat ->
  getm (get_heap h (map_loc T))
    ((pp, (enc t m ctr).1), (enc t m ctr).2) = Some y ->
  getm (get_heap h (map_loc T))
    ((pp, (enc t m0 i0).1), (enc t m0 i0).2) = Some y ->
  Pr_code (resolve (STCRP_option_strong_rom T C Mb anchor enc prp cap p q b)
    (SCHECK, ('nat × (Mb × 'nat), 'bool)) (j, (m, ctr))) h =
  Pr_code (ret b) (set_heap h count_loc (get_heap h count_loc).+1).
Proof.
move=> hr hp ht he hq hy hy0; simplify_linking.
rewrite /check_body Pr_code_get hr /= Pr_code_get hp /= Pr_code_get ht he.
rewrite /rom_charge Pr_code_get hq /= Pr_code_put.
rewrite /read_hash /rom_read Pr_code_get get_set_heap_neq // hy.
rewrite Pr_code_get get_set_heap_neq // hy0 /= eqxx.
by case: b.
Qed.

End Guards.
