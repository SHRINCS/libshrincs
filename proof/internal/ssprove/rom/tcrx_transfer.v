(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_transfer

    Translate TCRX state into an SM-TCR backend and the reduction's target
    metadata. The translation is deterministic and preserves all unrelated
    adversary locations. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr tcrx tcrx_orbit tcrx_table heap_erasure.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Transfer.
Context (T : thf) (partner : th_T T -> th_T T).

Definition transfer_ids := [:: 44; 45; 46; 47; 4100; 4101; 1010; 4300; 4301].

Definition transfer (h : heap) : heap :=
  let h0 := erase_heap transfer_ids h in
  let h1 := set_heap h0 (smtcr.tcr_pp_loc (orbit_thf T))
    (get_heap h (tcrx.tcrx_pp_loc T)) in
  let h2 := set_heap h1 (smtcr.tcr_tgts_loc (orbit_thf T))
    (mapm (encode_target T partner) (get_heap h (tcrx.tcrx_tgts_loc T))) in
  let h3 := set_heap h2 (smtcr.tcr_tws_loc (orbit_thf T))
    (map (orbit T partner) (get_heap h (tcrx.tcrx_tws_loc T))) in
  let h4 := set_heap h3 smtcr.tcr_rev_loc (get_heap h tcrx.tcrx_rev_loc) in
  let h5 := set_heap h4 (smtcr_rom.map_loc (orbit_thf T))
    (encode_table T partner (get_heap h (tcrx_rom.map_loc T))) in
  set_heap h5 smtcr_rom.count_loc (get_heap h tcrx_rom.count_loc).

Local Ltac transfer_gets :=
  repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq //].

Lemma transfer_pp h :
  get_heap (transfer h) (smtcr.tcr_pp_loc (orbit_thf T)) =
  get_heap h (tcrx.tcrx_pp_loc T).
Proof. rewrite /transfer; by transfer_gets. Qed.

Lemma transfer_targets h :
  get_heap (transfer h) (smtcr.tcr_tgts_loc (orbit_thf T)) =
  mapm (encode_target T partner) (get_heap h (tcrx.tcrx_tgts_loc T)).
Proof. rewrite /transfer; by transfer_gets. Qed.

Lemma transfer_tweaks h :
  get_heap (transfer h) (smtcr.tcr_tws_loc (orbit_thf T)) =
  map (orbit T partner) (get_heap h (tcrx.tcrx_tws_loc T)).
Proof. rewrite /transfer; by transfer_gets. Qed.

Lemma transfer_rev h : get_heap (transfer h) smtcr.tcr_rev_loc =
  get_heap h tcrx.tcrx_rev_loc.
Proof. rewrite /transfer; by transfer_gets. Qed.

Lemma transfer_table h :
  get_heap (transfer h) (smtcr_rom.map_loc (orbit_thf T)) =
  encode_table T partner (get_heap h (tcrx_rom.map_loc T)).
Proof. rewrite /transfer; by transfer_gets. Qed.

Lemma transfer_count h : get_heap (transfer h) smtcr_rom.count_loc =
  get_heap h tcrx_rom.count_loc.
Proof. rewrite /transfer; by transfer_gets. Qed.

Lemma transfer_get h (l : Location) : l.1 \notin transfer_ids ->
  get_heap (transfer h) l = get_heap h l.
Proof.
move=> hl.
have hn k : k \in transfer_ids -> l.1 != k.
{ move=> hk; apply/negP => /eqP he.
  by move: hl; rewrite he hk. }
rewrite /transfer !get_set_heap_neq; try by apply: hn.
exact: erase_heap_get hl.
Qed.

Lemma transfer_put_pp h pp :
  transfer (set_heap h (tcrx.tcrx_pp_loc T) pp) =
  set_heap (transfer h) (smtcr.tcr_pp_loc (orbit_thf T)) pp.
Proof.
rewrite /transfer.
transfer_gets.
rewrite erase_heap_hidden //.
apply/eq_fmap => k.
rewrite /set_heap !setmE.
case: (eqVneq k 44%nat) => [->|hk].
- by [].
- by [].
Qed.

Lemma transfer_put_targets h tgts :
  transfer (set_heap h (tcrx.tcrx_tgts_loc T) tgts) =
  set_heap (set_heap (transfer h) (tcrx.tcrx_tgts_loc T) tgts)
    (smtcr.tcr_tgts_loc (orbit_thf T)) (mapm (encode_target T partner) tgts).
Proof.
rewrite /transfer.
transfer_gets.
rewrite erase_heap_put //.
apply/eq_fmap => k.
rewrite /set_heap !setmE.
case: (eqVneq k 45%nat) => [->|h45]; first by [].
case: (eqVneq k 1011%nat) => [->|h1011]; first by [].
by [].
Qed.

Lemma transfer_put_tweaks h tws :
  transfer (set_heap h (tcrx.tcrx_tws_loc T) tws) =
  set_heap (set_heap (transfer h) (tcrx.tcrx_tws_loc T) tws)
    (smtcr.tcr_tws_loc (orbit_thf T)) (map (orbit T partner) tws).
Proof.
rewrite /transfer.
transfer_gets.
rewrite erase_heap_put //.
apply/eq_fmap => k.
rewrite /set_heap !setmE.
case: (eqVneq k 46%nat) => [->|h46]; first by [].
case: (eqVneq k 1012%nat) => [->|h1012]; first by [].
by [].
Qed.

Lemma transfer_put_rev h rev :
  transfer (set_heap h tcrx.tcrx_rev_loc rev) =
  set_heap (set_heap (transfer h) tcrx.tcrx_rev_loc rev) smtcr.tcr_rev_loc rev.
Proof.
rewrite /transfer.
transfer_gets.
rewrite erase_heap_put //.
apply/eq_fmap => k.
rewrite /set_heap !setmE.
case: (eqVneq k 47%nat) => [->|h47]; first by [].
case: (eqVneq k 1013%nat) => [->|h1013]; first by [].
by [].
Qed.

Lemma transfer_put_table h tab :
  transfer (set_heap h (tcrx_rom.map_loc T) tab) =
  set_heap (transfer h) (smtcr_rom.map_loc (orbit_thf T))
    (encode_table T partner tab).
Proof.
rewrite /transfer.
transfer_gets.
rewrite erase_heap_hidden //.
apply/eq_fmap => k.
rewrite /set_heap !setmE.
case: (eqVneq k 4100%nat) => [->|hk]; first by [].
by [].
Qed.

Lemma transfer_put_count h n :
  transfer (set_heap h tcrx_rom.count_loc n) =
  set_heap (transfer h) smtcr_rom.count_loc n.
Proof.
rewrite /transfer.
transfer_gets.
by rewrite erase_heap_hidden // set_heap_contract.
Qed.

End Transfer.
