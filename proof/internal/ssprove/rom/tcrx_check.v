(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_check

    The TCRX check is exactly the SM-TCR check at the reserved orbit,
    after filtering the stricter structural eligibility test. Both games
    charge the candidate before consulting the game bit. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr tcrx tcrx_orbit tcrx_table tcrx_transfer tcrx_reads
  tcrx_reduction tcrx_coupling tcrx_state
  completion completed_invariant heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Check.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p q : nat).
Context (partnerK : involutive partner).

Lemma transfer_rev_stored h :
  set_heap (transfer T partner h) smtcr.tcr_rev_loc
    (get_heap h tcrx.tcrx_rev_loc) = transfer T partner h.
Proof.
rewrite /transfer.
rewrite (set_heap_commut _ smtcr_rom.count_loc _ smtcr.tcr_rev_loc _) //.
rewrite (set_heap_commut _ (smtcr_rom.map_loc (orbit_thf T)) _
  smtcr.tcr_rev_loc _) //.
by rewrite set_heap_contract.
Qed.

Lemma backend_seed_known {A : choiceType} (k : th_PP T -> raw_code A) s pp :
  get_heap s (smtcr.tcr_pp_loc (orbit_thf T)) = Some pp ->
  completed_run (bind (smtcr_rom.get_pp (orbit_thf T)) k) s =
  completed_run (k pp) s.
Proof.
move=> hp.
rewrite /smtcr_rom.get_pp.
cbn [bind completed_run].
by rewrite hp.
Qed.

Local Opaque transfer smtcr_rom.get_pp tcrx_rom.get_pp
  smtcr_rom.read_hash tcrx_rom.read_hash.

Lemma transfer_check b j t m h : seed_ready T h ->
  completed_run (resolve (reduced_game T C partner p q b)
    (tcrx.XCHECK, ('nat × (th_T T × th_M T), 'bool)) (j, (t, m)))
    (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (resolve (tcrx_rom.TCRX_rom T C partner p q b)
      (tcrx.XCHECK, ('nat × (th_T T × th_M T), 'bool)) (j, (t, m))) h).
Proof.
move=> hi.
rewrite /reduced_game resolve_link /R_tcrx /resolve /= coerce_kleisliE.
cbn [code_link].
rewrite /tcrx_rom.TCRX_rom /resolve /= coerce_kleisliE.
cbn [code_link completed_run].
rewrite transfer_get // code_link_assertD !completed_assert.
case hr: (get_heap h tcrx.tcrx_rev_loc);
  last by rewrite dmarginE dlet_unit_ext.
have hs := hi hr.
case hp: (get_heap h (tcrx.tcrx_pp_loc T)) => [pp|];
  last by rewrite hp in hs.
cbn [code_link completed_run].
rewrite hp /assertD.
cbn [bind completed_run].
rewrite /smtcr_rom.SMTCR_rom /resolve /= coerce_kleisliE.
rewrite bind_assoc.
rewrite (backend_seed_known _ _ pp); first by rewrite transfer_pp hp.
have hw : set_heap (transfer T partner h) smtcr.tcr_rev_loc true =
    transfer T partner h by rewrite -hr transfer_rev_stored.
cbn [bind completed_run].
rewrite hw transfer_get //.
case ht: (getm (get_heap h (tcrx.tcrx_tgts_loc T)) j) => [[t0 m0]|];
  last by rewrite /= dmarginE dlet_unit_ext.
case he: (C t && ((t == t0) || (t == partner t0)) && (m != m0))%bool;
  last by rewrite /= dmarginE dlet_unit_ext.
move/andP: he => [/andP[hc ho] hm].
have horbit : orbit T partner t = orbit T partner t0.
{ apply/eqP; by rewrite (orbit_eq T partner partnerK). }
cbn [code_link].
rewrite bind_ret smtcr_rom.check_resolve /smtcr_rom.check_body.
cbn [completed_run].
rewrite transfer_rev hr completed_assert.
cbn [completed_run].
rewrite transfer_targets mapmE ht /omap /obind /encode_target /rom_charge.
cbn [oapp bind completed_run].
rewrite transfer_count.
case hq: (get_heap h tcrx_rom.count_loc < q)%nat; last first.
{ by rewrite /assertD !completed_bind_fail dmarginE dlet_unit_ext. }
rewrite /assertD.
cbn [bind completed_run].
rewrite -transfer_put_count.
rewrite (backend_seed_known _ _ pp);
  first by rewrite transfer_pp get_set_heap_neq // hp.
cbn [fst snd].
rewrite -{1}horbit.
eapply completed_transport_bind with
  (c0 := smtcr_rom.read_hash (orbit_thf T)
    (encode_input T partner ((pp, t), m)))
  (c1 := tcrx_rom.read_hash T ((pp, t), m)); first exact: transfer_read.
move=> y s.
eapply completed_transport_bind with
  (c0 := smtcr_rom.read_hash (orbit_thf T)
    (encode_input T partner ((pp, t0), m0)))
  (c1 := tcrx_rom.read_hash T ((pp, t0), m0)); first exact: transfer_read.
move=> y0 s'.
rewrite /= dmarginE dlet_unit_ext /tw_pair /=.
have hd : (t, m) != (t0, m0) by rewrite xpair_eqE negb_and hm orbT.
by rewrite hd; case: b.
Qed.

End Check.
