(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_coupling

    Exact simulations of the TCRX hash, evaluation and revelation oracles
    by the orbit reduction linked to SM-TCR. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr tcrx tcrx_orbit tcrx_table tcrx_transfer tcrx_reads
  tcrx_reduction completion completed_invariant heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Coupling.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p q : nat).

Definition reduced_game b := link (R_tcrx T C partner p)
  (smtcr_rom.SMTCR_rom (orbit_thf T) C p q b).

Lemma transfer_hash b x h :
  completed_run (resolve (reduced_game b)
    (tcrx_rom.HASH, (tcrx_rom.hash_input T, th_N T)) x) (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (resolve (tcrx_rom.TCRX_rom T C partner p q b)
      (tcrx_rom.HASH, (tcrx_rom.hash_input T, th_N T)) x) h).
Proof.
rewrite /reduced_game resolve_link /R_tcrx /resolve /= coerce_kleisliE.
cbn [code_link].
rewrite bind_ret /smtcr_rom.SMTCR_rom /tcrx_rom.TCRX_rom /resolve /=
  !coerce_kleisliE.
eapply completed_transport_bind with
  (c0 := rom_charge smtcr_rom.count_id q) (c1 := rom_charge tcrx_rom.count_id q);
  first exact: transfer_charge.
move=> u s; exact: transfer_read.
Qed.

Lemma transfer_reveal b h :
  completed_run (resolve (reduced_game b)
    (tcrx.XGETPP, ('unit, th_PP T)) tt) (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (resolve (tcrx_rom.TCRX_rom T C partner p q b)
      (tcrx.XGETPP, ('unit, th_PP T)) tt) h).
Proof.
rewrite /reduced_game resolve_link /R_tcrx /resolve /= coerce_kleisliE.
cbn [code_link].
rewrite /smtcr_rom.SMTCR_rom /tcrx_rom.TCRX_rom /resolve /= !coerce_kleisliE.
change (completed_run
  (bind (pp ← smtcr_rom.get_pp (orbit_thf T) ;;
      #put smtcr.tcr_rev_loc := true ;; ret pp)
    (fun pp => #put tcrx.tcrx_rev_loc := true ;; ret pp))
  (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (pp ← tcrx_rom.get_pp T ;;
      #put tcrx.tcrx_rev_loc := true ;; ret pp) h)).
rewrite bind_assoc.
eapply completed_transport_bind with
  (c0 := smtcr_rom.get_pp (orbit_thf T)) (c1 := tcrx_rom.get_pp T);
  first exact: transfer_seed.
move=> pp s.
cbn [bind completed_run].
rewrite dmarginE dlet_unit_ext /tw_pair /= transfer_put_rev.
by rewrite set_heap_commut.
Qed.

Context (partnerC : forall t, C (partner t) = C t).

Lemma transfer_eval b t m h :
  completed_run (resolve (reduced_game b)
    (EVAL, (th_T T × th_M T, th_N T)) (t, m)) (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (resolve (tcrx_rom.TCRX_rom T C partner p q b)
      (EVAL, (th_T T × th_M T, th_N T)) (t, m)) h).
Proof.
rewrite /reduced_game resolve_link /R_tcrx /resolve /= coerce_kleisliE.
cbn [code_link].
rewrite bind_ret /smtcr_rom.SMTCR_rom /tcrx_rom.TCRX_rom /resolve /=
  !coerce_kleisliE.
rewrite (orbit_class T partner C partnerC) !completed_assert.
case: (~~ C t); last by rewrite dmarginE dlet_unit_ext.
eapply completed_transport_bind with
  (c0 := smtcr_rom.get_pp (orbit_thf T)) (c1 := tcrx_rom.get_pp T);
  first exact: transfer_seed.
move=> pp s.
exact: (transfer_read T partner ((pp, t), m) s).
Qed.

End Coupling.
