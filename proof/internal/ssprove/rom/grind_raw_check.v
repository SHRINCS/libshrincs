(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_raw_check

    The single-target reduction forwards a charged check unchanged. The
    stored-seed invariant reconciles the two seed-read implementations. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_transport grind_normalize grind_seed.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr.
#[local] Open Scope package_scope.

Local Opaque stcrp_option_rom.read_hash stcrp_rom.read_hash.

Section Check.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T).

Lemma raw_check_transfer q b h j m ctr : ready T h ->
  Pr_code (stcrp_option_rom.check_body T C Mb enc q b j m ctr) (normalize T anchor h) =
  dmargin (tw_pair (normalize T anchor))
    (Pr_code (stcrp_rom.check_body T C Mb enc q b j m ctr) h).
Proof.
move=> hi.
rewrite /stcrp_option_rom.check_body /stcrp_rom.check_body.
rewrite !Pr_code_get normalize_get // !pr_assert.
case hr: (get_heap h tcr_rev_loc); last by rewrite dmarginE dlet_null_ext.
have hs := hi hr.
case hp: (get_heap h (tcr_pp_loc T)) => [pp|] in hs; last by [].
rewrite /getSome.
cbn [bind].
rewrite Pr_code_get normalize_get // hp assertD_true.
cbn [bind].
rewrite !Pr_code_get normalize_get //.
case: (getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j)
  => [[t [m0 i0]]|]; last by rewrite !Pr_code_ret dmarginE dlet_unit_ext.
case: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (m != m0));
  last by rewrite !Pr_code_ret dmarginE dlet_unit_ext.
rewrite /rom_charge.
cbn [bind].
rewrite !Pr_code_get normalize_get // !Pr_code_bind !pr_assert.
change stcrp_option_rom.count_id with stcrp_rom.count_id.
case hc: (get_heap h (rom_count_loc stcrp_rom.count_id) < q)%nat;
  last by rewrite !dlet_null_ext dmarginE dlet_null_ext.
rewrite !Pr_code_put !Pr_code_ret !dlet_unit_ext /= -normalize_put //.
rewrite /stcrp_rom.get_pp.
cbn [bind].
rewrite [in RHS]Pr_code_get get_set_heap_neq // hp.
cbn [bind].
apply: pr_transport_bind; first exact: (normalize_frame T Mb anchor _ (frame_read_valid T Mb _) _).
move=> y s.
apply: pr_transport_bind; first exact: (normalize_frame T Mb anchor _ (frame_read_valid T Mb _) _).
move=> y0 s'.
by rewrite !Pr_code_ret dmarginE dlet_unit_ext.
Qed.

End Check.
