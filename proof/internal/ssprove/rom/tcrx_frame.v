(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_frame

    The orbit-state translation commutes with adversary writes outside
    both games' private state. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr tcrx tcrx_orbit tcrx_table tcrx_transfer heap_erasure.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Frame.
Context (T : thf) (partner : th_T T -> th_T T).

Definition transfer_private_ids := transfer_ids ++ [:: 1011; 1012; 1013].

Lemma transfer_put h (l : Location) (v : l) :
  l.1 \notin transfer_private_ids ->
  transfer T partner (set_heap h l v) = set_heap (transfer T partner h) l v.
Proof.
move=> hl.
have hn (l' : Location) : l'.1 \in transfer_private_ids -> l'.1 != l.1.
{ move=> hk; apply/negP => /eqP he.
  by move: hl; rewrite -he hk. }
have he : l.1 \notin transfer_ids.
{ by move: hl; rewrite /transfer_private_ids mem_cat negb_or => /andP[]. }
rewrite /transfer !get_set_heap_neq; try by apply: hn.
rewrite erase_heap_put //.
do 6 (rewrite (set_heap_commut _ _ _ l v); try by apply: hn).
by [].
Qed.

End Frame.
