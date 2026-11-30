(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_query

    Target selection reserves exactly one SM-TCR tweak per partner orbit.
    The reduction's metadata writes and the backend's encoded writes
    together equal the translated TCRX state update. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr tcrx tcrx_orbit tcrx_table tcrx_transfer tcrx_reads
  tcrx_reduction tcrx_coupling completion completed_invariant heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Local Opaque transfer smtcr_rom.get_pp tcrx_rom.get_pp
  smtcr_rom.read_hash tcrx_rom.read_hash.

Section Query.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p q : nat).
Context (partnerK : involutive partner)
  (partnerC : forall t, C (partner t) = C t).

Lemma transfer_reserve h tgts tws :
  transfer T partner (set_heap (set_heap h (tcrx.tcrx_tgts_loc T) tgts)
    (tcrx.tcrx_tws_loc T) tws) =
  set_heap (set_heap
    (set_heap (set_heap (transfer T partner h) (tcrx.tcrx_tgts_loc T) tgts)
      (tcrx.tcrx_tws_loc T) tws)
    (smtcr.tcr_tgts_loc (orbit_thf T)) (mapm (encode_target T partner) tgts))
    (smtcr.tcr_tws_loc (orbit_thf T)) (map (orbit T partner) tws).
Proof.
rewrite transfer_put_tweaks transfer_put_targets.
by rewrite (set_heap_commut _ (smtcr.tcr_tgts_loc (orbit_thf T)) _
  (tcrx.tcrx_tws_loc T) tws).
Qed.

Lemma transfer_query b t m h :
  completed_run (resolve (reduced_game T C partner p q b)
    (tcrx.XQUERY, (th_T T × th_M T, th_N T)) (t, m)) (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (resolve (tcrx_rom.TCRX_rom T C partner p q b)
      (tcrx.XQUERY, (th_T T × th_M T, th_N T)) (t, m)) h).
Proof.
rewrite /reduced_game resolve_link /R_tcrx /resolve /= coerce_kleisliE.
cbn [code_link].
rewrite /tcrx_rom.TCRX_rom /resolve /= coerce_kleisliE.
rewrite code_link_assertD !completed_assert.
case hc: (C t); last by rewrite dmarginE dlet_unit_ext.
cbn [code_link completed_run].
rewrite transfer_get // code_link_assertD !completed_assert.
case hr: (~~ get_heap h tcrx.tcrx_rev_loc);
  last by rewrite dmarginE dlet_unit_ext.
cbn [code_link completed_run].
rewrite transfer_get // code_link_assertD !completed_assert.
case hp: (size (get_heap h (tcrx.tcrx_tws_loc T)) < p)%nat;
  last by rewrite dmarginE dlet_unit_ext.
rewrite code_link_assertD !completed_assert.
case ht: (t \notin get_heap h (tcrx.tcrx_tws_loc T));
  last by rewrite dmarginE dlet_unit_ext.
rewrite code_link_assertD !completed_assert.
case hu: (partner t \notin get_heap h (tcrx.tcrx_tws_loc T));
  last by rewrite dmarginE dlet_unit_ext.
cbn [code_link completed_run].
rewrite transfer_get // bind_ret.
rewrite smtcr_rom.query_resolve /smtcr_rom.query_body.
rewrite (orbit_class T partner C partnerC) hc completed_assert.
cbn [completed_run].
do 2 rewrite get_set_heap_neq //.
rewrite transfer_rev hr completed_assert.
cbn [completed_run].
do 2 rewrite get_set_heap_neq //.
rewrite transfer_tweaks size_map hp !completed_assert.
rewrite (orbit_mem T partner partnerK) negb_or ht hu.
cbn [andb completed_run].
do 2 rewrite get_set_heap_neq //.
rewrite transfer_targets.
rewrite -(encode_targets_set T partner (get_heap h (tcrx.tcrx_tgts_loc T))
  (size (get_heap h (tcrx.tcrx_tws_loc T))) (t, m)) -map_rcons.
rewrite -transfer_reserve.
eapply completed_transport_bind with
  (c0 := smtcr_rom.get_pp (orbit_thf T)) (c1 := tcrx_rom.get_pp T);
  first exact: transfer_seed.
move=> pp s.
exact: (transfer_read T partner ((pp, t), m) s).
Qed.

End Query.
