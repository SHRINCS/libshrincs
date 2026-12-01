(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_mixture

    The uniform full-tape mixture has the public game's output law and
    satisfies the exact adaptive ITSR win-probability bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer games.open_pre.
From Shrincs.internal.ssprove.lib.toolkit Require Import lossless.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr_average itsr_union itsr_probability itsr_numeric itsr_tapes itsr_trace
  itsr itsr_parser itsr_tape_bridge completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_tapes itsr_tape_bridge
  GRing.Theory Num.Theory Order.POrderTheory itsr_numeric.
#[local] Open Scope ring_scope.
#[local] Open Scope set_scope.
Local Opaque drat inv_pow2 Gamma.

Lemma uniform_pair_law (X Y : finType) :
  (drat (enum [the finType of (X * Y)%type]) : {distr (X * Y)%type / R}) =
  \dlet_(x <- (drat (enum X) : {distr X / R}))
  \dlet_(y <- (drat (enum Y) : {distr Y / R})) dunit (x,y).
Proof.
apply:distr_ext=>-[x y].
rewrite itsr_average_bind /itsr_average.
under eq_bigr=>a _ do rewrite itsr_average_bind /itsr_average.
under eq_bigr do rewrite big_distrr.
rewrite pair_big /= (bigD1 (x,y)) //= dunit1E eqxx mulr1.
have hz : (\sum_(z : X * Y | z != (x,y)) drat (enum X) z.1 *
    (drat (enum Y) z.2 * dunit z (x,y))) = (0 : R).
{ apply:big1=>z hn; by rewrite dunit1E (negbTE hn) mulr0 mulr0. }
under eq_bigr=>z hn do rewrite -(surjective_pairing z).
by rewrite hz addr0 !uniform_finite_point card_prod natrM invfM.
Qed.

Lemma uniform_finite_weight (X : finType) :
  (0 < #|X|)%nat -> dweight (drat (enum X) : {distr X / R}) = 1.
Proof.
move=>hp; rewrite -itsr_average_event /itsr_average.
under eq_bigr do rewrite mulr1 uniform_finite_point.
rewrite sumr_const -mulr_natl cardT.
by rewrite -cardE divff // pnatr_eq0 -lt0n.
Qed.

Definition frozen_tape_run p q b (A : choiceType) (c : raw_code A) :=
  \dlet_(z <- itsr_tape_law p q) completed_run
    (code_link c (trace_game shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse
      true p q b))
    (set_heap empty_heap (tape_loc shrincs_itsr_khf) (pack_tape p q z.1 z.2)).

Lemma frozen_tape_weight p q b A c : dweight (frozen_tape_run p q b A c) = 1.
Proof.
apply:dweight_dlet_one; last by move=>z; exact:completed_run_weight.
apply:uniform_finite_weight.
rewrite /itsr_tape_space card_prod muln_gt0.
by rewrite !full_tapes_nonempty.
Qed.

Lemma frozen_tape_win_bound p d b L
    (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf)) A c
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c) :
  \P_[frozen_tape_run p d.+1 b A c] (fun out => get_heap out.2 won_loc) <=
    d.+1%:R * Gamma 10 p + Pull d p.
Proof.
rewrite /frozen_tape_run -itsr_pr_bool dlet_dlet_ext itsr_average_bind.
apply: (le_trans (y := itsr_average (itsr_tape_space p d.+1)
  (itsr_tape_law p d.+1) (fun z => tape_cost p d.+1 z.1 z.2))).
- apply:itsr_average_le=>z; rewrite itsr_pr_bool.
  exact: fixed_tape_win_bound p d.+1 b z.1 z.2 L sepL A c vc.
- by rewrite average_tape_cost.
Qed.

Lemma public_frozen_output p q b L
    (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf)) A c
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c) :
  dfst (completed_run
    (code_link c (ITSR_rom shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse p q b))
    empty_heap) = dfst (frozen_tape_run p q b A c).
Proof.
rewrite (public_tape_output shrincs_itsr_entry shrincs_itsr_parse p q b L sepL A c vc).
rewrite /frozen_tape_run /itsr_tape_law uniform_pair_law dlet_dlet_ext.
rewrite dmargin_dlet_ext.
apply:eq_dlet=>us; rewrite dlet_dlet_ext dmargin_dlet_ext.
apply:eq_dlet=>vs; by rewrite dlet_unit_ext.
Qed.
