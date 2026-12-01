(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_adaptive_certificate

    Fixed, injective challenge-time certificates cost at most eps^m
    under arbitrary adaptive adversary code, including aborted runs.
    The frozen tape can be fixed before applying this bound. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_history itsr_queries itsr_checks itsr_frozen
  itsr_certificate itsr_query_potential itsr_other_potential
  completed_potential completed_invariant completion.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_history itsr_queries
  itsr_checks itsr_frozen itsr_certificate itsr_query_potential itsr_other_potential
  GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Module itsr_adaptive_certificate.
Section AdaptiveCertificate.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).
Context (hd : LosslessCode (kh_dN F)) (hk : LosslessCode (kh_dK F)).
Context (I : finType) (idx tau : I -> nat) (eps : Axioms.R).
Context (heps : 0 <= eps) (htau : injective tau)
  (hpoint : forall k, Pr_fst (kh_dK F) k <= eps).

Definition certificate_state p q h := frozen_state F p q h /\ pull_history h.

Lemma certificate_oracle p q b o (x : src o) : fhas (I_ITSR_rom F) o ->
  completed_preserves (certificate_state p q)
    (resolve (trace_game F E parse true p q b) o x).
Proof.
move=> ho h [hf hh] out hout; split.
- exact: (frozen_state_oracle F hd E parse p q b o x ho h hf out hout).
- exact: (oracle_history F E parse true p q b o x ho h hh out hout).
Qed.

Lemma certificate_contract p q b o (x : src o) h :
  fhas (I_ITSR_rom F) o -> certificate_state p q h ->
  contracts (pull_potential I idx tau eps)
    (resolve (trace_game F E parse true p q b) o x) h.
Proof.
move=> ho [hf hh]; fmap_invert ho.
- rewrite query_resolve.
  apply: (query_contract F I idx tau eps heps htau hk hpoint).
  + exact (frozen_origins F p q h hf).1.
  + exact hh.1.
- rewrite check_resolve; exact: check_contract heps.
- rewrite hash_resolve; exact: hash_contract heps.
Qed.

Context (L : Locations) (sepL : fseparate L (itsr_trace.locations F)).

Lemma private_certificate_locations (l : Location) : fhas L l ->
  itsr_count_loc.1 != l.1 /\ pulls_loc.1 != l.1.
Proof.
move=> hl; have hn := notin_has_separate _ _ _ hl sepL.
move: hn; rewrite /itsr_trace.locations domm_union in_fsetU negb_or
  /itsr_rom.locations /ghost_locations !domm_mkfmap !inE !negb_or /=.
move=> /andP [/and5P [_ hic _ _ _] /and5P [_ _ hp _ _]].
by split; rewrite eq_sym.
Qed.

Lemma private_certificate_put p q h (l : Location) (v : l) :
  fhas L l -> certificate_state p q h -> certificate_state p q (set_heap h l v).
Proof.
move=> hl [hf hh]; split.
- exact: (frozen_state_put F L sepL p q h l v hl hf).
- have [hc hp] := private_certificate_locations l hl.
  exact: pull_history_put hp hc hh.
Qed.

Lemma private_potential_put h (l : Location) (v : l) : fhas L l ->
  pull_potential I idx tau eps (set_heap h l v) = pull_potential I idx tau eps h.
Proof.
move=> hl; have [hc hp] := private_certificate_locations l hl.
exact: pull_potential_put hc hp.
Qed.

Lemma adaptive_pull_potential p q b (A : choiceType) (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom F) c) h : certificate_state p q h ->
  (\dlet_(out <- completed_run (code_link c (trace_game F E parse true p q b)) h)
    dunit (pull_certificate I idx tau (get_heap out.2 pulls_loc))) true <=
      pull_potential I idx tau eps h.
Proof.
move=> hi.
eapply completed_potential_link with (P := certificate_state p q) (L := L)
  (I := I_ITSR_rom F) (V := pull_potential I idx tau eps)
  (E := fun s => dunit (pull_certificate I idx tau (get_heap s pulls_loc)))
  (c := c) (h := h).
- move=> s; exact: pull_value_ge0.
- move=> s hs; rewrite dunit1E eqb_id.
  exact: pull_value_complete heps hs.2.1.
- move=> s l v hl hs; exact: private_certificate_put hl hs.
- move=> s l v hl; exact: private_potential_put hl.
- move=> o x ho; exact: certificate_oracle ho.
- move=> o x ho s hs; exact: certificate_contract ho hs.
- exact vc.
- exact hi.
Qed.

Lemma adaptive_pull_bound p q b (A : choiceType) (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom F) c) h :
  certificate_state p q h -> get_heap h itsr_count_loc = 0%nat ->
  (\dlet_(out <- completed_run (code_link c (trace_game F E parse true p q b)) h)
    dunit (pull_certificate I idx tau (get_heap out.2 pulls_loc))) true <=
      eps ^+ #|I|.
Proof.
move=> hi hc.
have hv := adaptive_pull_potential p q b A c vc h hi.
by move: hv; rewrite /pull_potential hc pull_value_zero.
Qed.

End AdaptiveCertificate.
End itsr_adaptive_certificate.
