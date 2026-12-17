(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.invariant

    Every returned signature belongs to an attempted message. GEN, HASH
    and the adversary's private writes leave the two logs untouched. Each
    admitted SIGN records its message before the possibly failing signing
    procedure, then records only successful answers. *)

From Shrincs.internal.ssprove.lib Require Import
  prelude guard.path_rom toolkit.probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.suf Require Import games.
From mathcomp Require Import reals distr realsum.

Import PackageNotation Shrincs.games.path_rom Shrincs.internal.ssprove.suf.games.
#[local] Open Scope package_scope.

(** Code with no imports preserves a predicate closed under writes to
    its own locations. Both routers use this for their history invariants. *)
Lemma preserves_state_closed (L : Locations) {A : choiceType} (c : raw_code A)
    (P : heap -> Prop) (vc : ValidCode L [interface] c) :
  (forall (l : Location) (v : l), fhas L l ->
    forall h, P h -> P (set_heap h l v)) -> preserves_state P c.
Proof.
  move=> hw.
  rewrite -(code_link_scheme L A c emptym vc).
  apply: preserves_state_link vc hw _.
  by move=> o /fhas_empty.
Qed.

Section Invariant.
Context (S : path_rom_scheme).

Definition consistent (h : heap) : Prop :=
  log_consistent S (get_heap h (ps_log_loc S)) (get_heap h (returned_loc S)).

Lemma consistent_empty : consistent empty_heap.
Proof. exact: log_consistent_empty. Qed.

Lemma consistent_put h (l : Location) (v : l) :
  l.1 != (ps_log_loc S).1 -> l.1 != (returned_loc S).1 ->
  consistent h -> consistent (set_heap h l v).
Proof.
  move=> ha ht.
  by rewrite /consistent !get_set_heap_neq // eq_sym.
Qed.

Lemma consistent_frame (L : Locations) {A : choiceType} (c : raw_code A) :
  (forall l : Location, fhas L l ->
     l.1 != (ps_log_loc S).1 /\ l.1 != (returned_loc S).1) ->
  ValidCode L [interface] c -> preserves_state consistent c.
Proof.
  move=> hn vc.
  apply: preserves_state_closed vc _.
  move=> l v hl h hc.
  case: (hn l hl) => ha ht.
  exact: consistent_put ha ht hc.
Qed.

Lemma consistent_attempt h cm :
  consistent h ->
  consistent (set_heap (set_heap h ps_scnt_loc (get_heap h ps_scnt_loc).+1)
    (ps_log_loc S) (cm :: get_heap h (ps_log_loc S))).
Proof.
  move=> hc.
  rewrite /consistent get_set_heap_eq !get_set_heap_neq //.
  exact: log_consistent_attempt hc.
Qed.

Lemma consistent_legacy_sign q_s (q : ps_Msg S × 'bool) :
  preserves_state consistent (path_rom.sign_body S q_s q).
Proof.
  move=> h hc out.
  case hst: (get_heap h (ps_st_loc S)) => [st|].
  2: by rewrite (ps_sign_no_key S q_s q h hst) Pr_code_fail in_dinsupp dnullE eqxx.
  case hd: (get_heap h ps_done_loc).
  1: by rewrite (ps_sign_after_forge S q_s q h hd) Pr_code_fail in_dinsupp dnullE eqxx.
  case hq: (get_heap h ps_scnt_loc < q_s)%nat.
  2: {
    have he : (q_s <= get_heap h ps_scnt_loc)%nat by rewrite leqNgt hq.
    by rewrite (ps_sign_budget_abort S q_s q h st hst hd he)
      Pr_code_fail in_dinsupp dnullE eqxx.
  }
  have hc' := consistent_attempt h q.1 hc.
  case hm: (ps_message_valid S q.1).
  - (* After the attempt only the successor state and shared table change. *)
    rewrite (ps_sign_transition S q_s q h st hst hd hq hm).
    apply: (consistent_frame [fmap ps_st_loc S; ps_rom_loc S] _ _ _ _ hc').
    + by move=> l hl; fmap_invert hl.
    + unfold optional_lookup, shared_lookup.
      ssprove_valid.
  - (* Refusal preserves the new attempt. *)
    have hi : ~~ ps_message_valid S q.1 by rewrite hm.
    rewrite (ps_sign_domain_refusal S q_s q h st hst hd hq hi)
      Pr_code_ret => /in_dunit ->.
    exact: hc'.
Qed.

Lemma consistent_sign q_s (q : ps_Msg S × 'bool) :
  preserves_state consistent (sign_with_log S q_s q).
Proof.
  move=> h hc out.
  rewrite /sign_with_log Pr_code_bind => /dinsupp_dlet [[response h'] hr ho].
  have hc' : consistent h' := consistent_legacy_sign q_s q h hc (response,h') hr.
  have hm : q.1 \in get_heap h' (ps_log_loc S).
  { apply/negPn/negP => hout.
    by move: hr; rewrite in_dinsupp (ps_sign_log S q_s q h response h' hout) eqxx. }
  clear hr.
  move: ho.
  rewrite -in_dinsupp /record_return.
  case: response => [sig|].
  - (* Only a successful answer extends the return log. *)
    rewrite Pr_code_get Pr_code_put Pr_code_ret => /in_dunit -> /=.
    rewrite /consistent get_set_heap_eq get_set_heap_neq //.
    exact: log_consistent_return hc' hm.
  - by rewrite Pr_code_ret => /in_dunit ->.
Qed.

Lemma consistent_prefix accept q_s q_h bit (L : Locations)
    (sepL : fseparate L (locations S)) {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (I_EUCMA_prefix S) c) :
  preserves_state consistent (code_link c (experiment S accept q_s q_h bit)).
Proof.
  apply: preserves_state_link vc _ _.
  - move=> l v hl h hc.
    have hn := notin_has_separate _ _ _ hl sepL.
    rewrite /locations /ps_locations domm_union in_fsetU !domm_mkfmap
      !inE /= !negb_or in hn.
    case/andP: hn => /andP [_ /andP [ha _]] ht.
    exact: consistent_put ha ht hc.
  - move=> o ho x.
    fmap_invert ho.
    + (* GEN *)
      rewrite /experiment /resolve /= coerce_kleisliE.
      apply: (consistent_frame [fmap ps_st_loc S; ps_done_loc]).
      * by move=> l hl; fmap_invert hl.
      * unfold gen_body.
        ssprove_valid.
    + (* SIGN *)
      rewrite /experiment /resolve /= coerce_kleisliE.
      exact: consistent_sign.
    + (* HASH *)
      rewrite /experiment /resolve /= coerce_kleisliE.
      apply: (consistent_frame [fmap ps_done_loc; ps_hcnt_loc; ps_rom_loc S]).
      * by move=> l hl; fmap_invert hl.
      * unfold hash_body, shared_lookup.
        ssprove_valid.
Qed.

End Invariant.
