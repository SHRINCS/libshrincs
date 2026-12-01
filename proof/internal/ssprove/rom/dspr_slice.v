(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_slice

    The slice has the full finite input cardinality. Its missing entries
    account for all but the one reserved target and charged HASH entries. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import dspr dspr_state.

Import PackageNotation dspr_rom.
#[local] Open Scope package_scope.

Section Slice.
Context (T : thf) (encode : dspr.node -> th_M T) (he : injective encode).

Lemma dspr_slice_size pp t : size (slice_keys T encode pp t) = #|dspr.finite_node|.
Proof.
have hf : injective (fun z : dspr.finite_node => ((pp,t),encode z)).
{ move=> x y heq; case: heq => heq; exact: he heq. }
have hu : uniq [seq ((pp,t),encode z) | z <- enum dspr.finite_node].
{ rewrite map_inj_uniq //; exact: enum_uniq. }
move: hu; rewrite uniq_size_fset => /eqP <-.
rewrite size_map; exact: esym (cardT dspr.finite_node).
Qed.

Lemma dspr_missing_size pp t tab :
  (#|dspr.finite_node| <= size (missing_keys T encode pp t tab) + dspr_load T pp t tab)%nat.
Proof.
have hs : fset_filter (fun z => z \in domm tab) (slice_keys T encode pp t) `<=`
    fset_filter (fun z => z.1 == (pp,t)) (domm tab).
{ apply/fsubsetP => z.
  rewrite !in_fset_filter => /andP[hz hk].
  move: hk; rewrite /slice_keys in_fset => /mapP[x _ heq].
  subst z; by rewrite /= eqxx. }
have hb := fsubset_leq_size hs.
rewrite !val_fset_filter !size_filter in hb.
rewrite -(dspr_slice_size pp t) /missing_keys size_filter /dspr_load
  -(count_predC (fun z => z \in domm tab) (slice_keys T encode pp t)) addnC.
exact: leq_add (leqnn _) hb.
Qed.

Lemma dspr_missing_budget C N (enc : 'I_N -> th_N T) h pp t :
  dspr_state T encode C N enc h -> C t ->
  (#|dspr.finite_node| - 1 <=
    size (missing_keys T encode pp t (get_heap h (map_loc T))) + get_heap h count_loc)%nat.
Proof.
move=> hh ht.
have hb := dspr_missing_size pp t (get_heap h (map_loc T)).
have hl := dspr_state_load T encode C N enc h hh pp t ht.
have hl' : (dspr_load T pp t (get_heap h (map_loc T)) <= (get_heap h count_loc).+1)%nat.
{ apply: leq_trans hl _; rewrite -addn1; exact: leq_add (leqnn _) (leq_b1 _). }
have hb' := leq_trans hb (leq_add (leqnn _) hl').
by move: hb'; rewrite addnS -add1n -leq_subLR.
Qed.

End Slice.
