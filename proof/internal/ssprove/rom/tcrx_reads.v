(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_reads

    Exact transport of seed sampling, charged calls and lazy table reads.
    These are the shared effects of TCRX and its SM-TCR reduction. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr tcrx tcrx_orbit tcrx_table tcrx_transfer
  completion completed_invariant completed_kernel heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Reads.
Context (T : thf) (partner : th_T T -> th_T T).

Lemma transfer_dist {A : choice_type} (d : dist A) h :
  completed_run d (transfer T partner h) =
  dmargin (tw_pair (transfer T partner)) (completed_run d h).
Proof.
have hk : (\dlet_(s <- dunit (transfer T partner h)) completed_run d s) =
    lift_heap (fun s => dunit (transfer T partner s)) (completed_run d h).
{ eapply completed_kernel_frame with (L := emptym)
    (K := fun s => dunit (transfer T partner s)) (h := h).
  - by move=> s l /fhas_empty.
  - by move=> s l v /fhas_empty.
  - exact: prog_valid. }
by rewrite dlet_unit_ext lift_heap_unit in hk.
Qed.

Lemma transfer_read x h :
  completed_run (smtcr_rom.read_hash (orbit_thf T) (encode_input T partner x))
    (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (tcrx_rom.read_hash T x) h).
Proof.
rewrite /smtcr_rom.read_hash /tcrx_rom.read_hash /rom_read.
cbn [completed_run].
rewrite transfer_table encode_table_get.
case: (getm (get_heap h (tcrx_rom.map_loc T)) x) => [y|].
- by rewrite /= dmarginE dlet_unit_ext.
- eapply completed_transport_bind with (c0 := th_dN T) (c1 := th_dN T);
    first exact: transfer_dist.
  move=> y s.
  cbn [completed_run].
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  by rewrite transfer_put_table encode_table_set.
Qed.

Lemma transfer_seed h :
  completed_run (smtcr_rom.get_pp (orbit_thf T)) (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (tcrx_rom.get_pp T) h).
Proof.
rewrite /smtcr_rom.get_pp /tcrx_rom.get_pp.
cbn [completed_run].
rewrite transfer_pp.
case: (get_heap h (tcrx.tcrx_pp_loc T)) => [pp|].
- by rewrite /= dmarginE dlet_unit_ext.
- eapply completed_transport_bind with (c0 := th_dPP T) (c1 := th_dPP T);
    first exact: transfer_dist.
  move=> pp s.
  cbn [completed_run].
  by rewrite dmarginE dlet_unit_ext /tw_pair /= transfer_put_pp.
Qed.

Lemma transfer_charge q h :
  completed_run (rom_charge smtcr_rom.count_id q) (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (rom_charge tcrx_rom.count_id q) h).
Proof.
rewrite /rom_charge.
cbn [completed_run].
rewrite transfer_count !completed_assert.
case: (get_heap h tcrx_rom.count_loc < q)%nat;
  last by rewrite dmarginE dlet_unit_ext.
cbn [completed_run].
by rewrite dmarginE dlet_unit_ext /tw_pair /= transfer_put_count.
Qed.

End Reads.
