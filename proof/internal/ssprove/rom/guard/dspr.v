(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.guard.dspr

    The canonical prefix and single terminal check have bit-independent
    guards. A valid terminal target consumes one shared HASH/CHECK credit. *)

From Shrincs.internal.ssprove.lib Require Import prelude guard.common.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma dspr_rom_hash_bit_independent (T : thf)
    (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q n : nat)
    (x : dspr_rom.hash_input T) (answer : bool) :
  AdvOf (dspr_rom.DSPR_rom T encode C p q)
    (guard_calls (dspr_rom.HASH, (dspr_rom.hash_input T, th_N T)) x n answer) = 0%R.
Proof.
apply: guard_adv_oracle_eq.
simplify_linking.
reflexivity.
Qed.

Import PackageNotation dspr_rom.
#[local] Open Scope package_scope.

Section Guards.
Context (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool) (p q : nat).
Let G b := DSPR_rom T encode C p q b.

Lemma dspr_rom_prefix_bit_independent o (ho : fhas (I_DSPR_prefix T) o) x :
  resolve (G true) o x = resolve (G false) o x.
Proof. fmap_invert ho; simplify_linking; reflexivity. Qed.

Lemma dspr_rom_prefix_done_abort b o (ho : fhas (I_DSPR_prefix T) o) x h :
  get_heap h dspr.done_loc = true ->
  Pr_code (resolve (G b) o x) h = Pr_code fail h.
Proof.
move=> hd; fmap_invert ho.
- case: x => t x; simplify_linking; by rewrite Pr_code_get hd.
- case: x; simplify_linking; by rewrite Pr_code_get hd.
- case: x => t m; simplify_linking; by rewrite Pr_code_get hd.
- simplify_linking; by rewrite Pr_code_get hd.
Qed.

Lemma dspr_rom_query_class_abort b t x h : ~~ C t ->
  Pr_code (resolve (G b) (dspr.DQUERY, (th_T T × dspr.node, th_N T)) (t,x)) h =
  Pr_code fail h.
Proof.
move=> hc; simplify_linking; rewrite Pr_code_get.
case: (get_heap h dspr.done_loc) => //=.
by rewrite (negbTE hc).
Qed.

Lemma dspr_rom_query_phase_abort b t x h : get_heap h dspr.revealed_loc = true ->
  Pr_code (resolve (G b) (dspr.DQUERY, (th_T T × dspr.node, th_N T)) (t,x)) h =
  Pr_code fail h.
Proof.
move=> hr; simplify_linking; rewrite Pr_code_get.
case: (get_heap h dspr.done_loc) => //=; case: (C t) => //=.
by rewrite Pr_code_get hr.
Qed.

Lemma dspr_rom_query_cap_abort b t x h :
  (p <= size (get_heap h (dspr.tweaks_loc T)))%nat ->
  Pr_code (resolve (G b) (dspr.DQUERY, (th_T T × dspr.node, th_N T)) (t,x)) h =
  Pr_code fail h.
Proof.
move=> hp; simplify_linking; rewrite Pr_code_get.
case: (get_heap h dspr.done_loc) => //=; case: (C t) => //=.
rewrite Pr_code_get; case: (get_heap h dspr.revealed_loc) => //=.
by rewrite Pr_code_get ltnNge hp.
Qed.

Lemma dspr_rom_query_duplicate_abort b t x h : t \in get_heap h (dspr.tweaks_loc T) ->
  Pr_code (resolve (G b) (dspr.DQUERY, (th_T T × dspr.node, th_N T)) (t,x)) h =
  Pr_code fail h.
Proof.
move=> ht; simplify_linking; rewrite Pr_code_get.
case: (get_heap h dspr.done_loc) => //=; case: (C t) => //=.
rewrite Pr_code_get; case: (get_heap h dspr.revealed_loc) => //=.
rewrite Pr_code_get ht /=; by case: (_ < p)%nat.
Qed.

Lemma dspr_rom_eval_class_abort b t m h : C t ->
  Pr_code (resolve (G b) (EVAL, (th_T T × th_M T, th_N T)) (t,m)) h =
  Pr_code fail h.
Proof.
move=> hc; simplify_linking; rewrite Pr_code_get.
case: (get_heap h dspr.done_loc) => //=; by rewrite hc.
Qed.

Lemma dspr_rom_hash_budget_abort b z h : (q <= get_heap h count_loc)%nat ->
  Pr_code (resolve (G b) (HASH, (hash_input T, th_N T)) z) h = Pr_code fail h.
Proof.
move=> hq; simplify_linking; rewrite Pr_code_get.
case: (get_heap h dspr.done_loc) => //=.
rewrite /charge /rom_charge Pr_code_get ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma dspr_rom_check_done_abort b candidate h : get_heap h dspr.done_loc = true ->
  Pr_code (check_body T encode q b candidate) h = Pr_code fail h.
Proof. move=> hd; by rewrite /check_body Pr_code_get hd. Qed.

Lemma dspr_rom_check_phase_abort b candidate h : get_heap h dspr.revealed_loc = false ->
  Pr_code (check_body T encode q b candidate) h = Pr_code fail h.
Proof.
move=> hr; rewrite /check_body Pr_code_get.
case: (get_heap h dspr.done_loc) => //=; by rewrite Pr_code_get hr.
Qed.

Lemma dspr_rom_check_seed_abort b candidate h : get_heap h (dspr.pp_loc T) = None ->
  Pr_code (check_body T encode q b candidate) h = Pr_code fail h.
Proof.
move=> hp; rewrite /check_body Pr_code_get.
case: (get_heap h dspr.done_loc) => //=.
rewrite Pr_code_get; case: (get_heap h dspr.revealed_loc) => //=.
by rewrite Pr_code_get hp.
Qed.

Lemma dspr_rom_check_missing_target b candidate h pp :
  get_heap h dspr.done_loc = false -> get_heap h dspr.revealed_loc = true ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  getm (get_heap h (dspr.targets_loc T)) candidate.1 = None ->
  Pr_code (check_body T encode q b candidate) h =
  Pr_code (ret false) (set_heap h dspr.done_loc true).
Proof.
move=> hd hr hp ht.
by rewrite /check_body Pr_code_get hd Pr_code_get hr Pr_code_get hp
  Pr_code_get Pr_code_put ht.
Qed.

Lemma dspr_rom_check_budget_abort b candidate h pp t x :
  get_heap h dspr.done_loc = false -> get_heap h dspr.revealed_loc = true ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  getm (get_heap h (dspr.targets_loc T)) candidate.1 = Some (t,x) ->
  (q <= get_heap h count_loc)%nat ->
  Pr_code (check_body T encode q b candidate) h = Pr_code fail h.
Proof.
move=> hd hr hp ht hq.
rewrite /check_body Pr_code_get hd Pr_code_get hr Pr_code_get hp
  Pr_code_get Pr_code_put ht /charge /rom_charge Pr_code_get get_set_heap_neq //.
rewrite ltnNge hq /=.
by rewrite !Pr_code_sample !dlet_null_ext.
Qed.

Lemma dspr_rom_check_charged b candidate h pp t x :
  get_heap h dspr.done_loc = false -> get_heap h dspr.revealed_loc = true ->
  get_heap h (dspr.pp_loc T) = Some pp ->
  getm (get_heap h (dspr.targets_loc T)) candidate.1 = Some (t,x) ->
  (get_heap h count_loc < q)%nat ->
  Pr_code (check_body T encode q b candidate) h =
  Pr_code (sp ← has_second_preimage T encode pp t x ;;
    ret (if b then sp == candidate.2 else sp))
    (set_heap (set_heap h dspr.done_loc true) count_loc (get_heap h count_loc).+1).
Proof.
move=> hd hr hp ht hq.
rewrite /check_body Pr_code_get hd Pr_code_get hr Pr_code_get hp
  Pr_code_get Pr_code_put ht /charge /rom_charge Pr_code_get get_set_heap_neq //.
by rewrite hq Pr_code_put.
Qed.

End Guards.
