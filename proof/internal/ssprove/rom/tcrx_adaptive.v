(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_adaptive

    The five exact oracle simulations lift to every adaptive adversary,
    including aborted runs. Only the seed-ready protocol invariant is needed;
    the probability bound itself is inherited from SM-TCR. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr tcrx tcrx_orbit tcrx_transfer tcrx_frame tcrx_reduction
  tcrx_coupling tcrx_query tcrx_check tcrx_state
  completion completed_invariant completed_kernel heap_erasure smud_warm.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Local Opaque transfer.

Section Adaptive.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p q : nat).
Context (partnerK : involutive partner)
  (partnerC : forall t, C (partner t) = C t).

Lemma transfer_oracle b o x h : fhas (tcrx_rom.I_TCRX_rom T) o ->
  seed_ready T h ->
  completed_run (resolve (reduced_game T C partner p q b) o x)
    (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (resolve (tcrx_rom.TCRX_rom T C partner p q b) o x) h).
Proof.
move=> ho hi; fmap_invert ho.
- case: x => t m; exact: transfer_query.
- case: x; exact: transfer_reveal.
- case: x => j [t m]; exact: transfer_check.
- case: x => t m; exact: transfer_eval.
- exact: transfer_hash.
Qed.

Lemma transfer_adaptive b (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 \notin transfer_private_ids)
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (tcrx_rom.I_TCRX_rom T) c) h : seed_ready T h ->
  completed_run (code_link c (reduced_game T C partner p q b))
    (transfer T partner h) =
  dmargin (tw_pair (transfer T partner))
    (completed_run (code_link c (tcrx_rom.TCRX_rom T C partner p q b)) h).
Proof.
move=> hi.
have hn l k : fhas L l -> k \in transfer_private_ids -> l.1 != k.
{ move=> hl hk; apply/negP => /eqP he.
  by move: (hloc l hl); rewrite he hk. }
have hk : (\dlet_(s <- dunit (transfer T partner h))
    completed_run (code_link c (reduced_game T C partner p q b)) s) =
    lift_heap (fun s => dunit (transfer T partner s))
      (completed_run (code_link c (tcrx_rom.TCRX_rom T C partner p q b)) h).
{ eapply completed_kernel_link with
    (G0 := reduced_game T C partner p q b)
    (G1 := (tcrx_rom.TCRX_rom T C partner p q b : raw_package))
    (I := tcrx_rom.I_TCRX_rom T) (L := L)
    (K := fun s => dunit (transfer T partner s))
    (Inv := seed_ready T) (c := c) (h := h).
  - move=> s l hl s' /in_dunit ->.
    apply: transfer_get.
    by move: (hloc l hl); rewrite /transfer_private_ids mem_cat negb_or => /andP[].
  - move=> s l v hl.
    by rewrite dmarginE dlet_unit_ext transfer_put //; exact: hloc.
  - move=> s l v hl hs.
    apply: seed_ready_put => //; by apply: hn hl _.
  - move=> o x ho s hs.
    rewrite dlet_unit_ext lift_heap_unit.
    exact: transfer_oracle ho hs.
  - move=> o x ho.
    exact: seed_ready_oracle.
  - exact: vc.
  - exact: hi. }
by rewrite dlet_unit_ext lift_heap_unit in hk.
Qed.

Lemma transfer_output b (L : Locations)
    (hloc : forall l : Location, fhas L l -> l.1 \notin transfer_private_ids)
    {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (tcrx_rom.I_TCRX_rom T) c) h a : seed_ready T h ->
  dfst (Pr_code (code_link c (reduced_game T C partner p q b))
    (transfer T partner h)) a =
  dfst (Pr_code (code_link c (tcrx_rom.TCRX_rom T C partner p q b)) h) a.
Proof.
move=> hi.
rewrite -!completed_fst_some (transfer_adaptive b L hloc c vc h hi).
rewrite dmarginE dlet_dmargin_ext [in RHS]dmarginE.
by [].
Qed.

End Adaptive.
