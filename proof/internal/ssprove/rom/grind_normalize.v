(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_normalize

    Translate a raw reservation list to its anchors. All shared random
    table operations commute with this private bookkeeping translation. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import grind grind_transport.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr stcrp_option_rom.
#[local] Open Scope package_scope.

Lemma raw_seed_same T : stcrp_rom.get_pp T = stcrp_option_rom.get_pp T.
Proof. by []. Qed.
Lemma raw_search_same T C Mb enc prp pp t m cs :
  stcrp_rom.search T C Mb enc prp pp t m cs =
  stcrp_option_rom.search T C Mb enc prp pp t m cs.
Proof. by []. Qed.

Section Normalize.
Context (T : thf) (Mb : choice_type) (anchor : th_T T -> th_T T).

Definition normalize h :=
  set_heap h (tcr_tws_loc T) (map anchor (get_heap h (tcr_tws_loc T))).

Lemma normalize_get h l : l.1 != (tcr_tws_loc T).1 ->
  get_heap (normalize h) l = get_heap h l.
Proof. exact: get_set_heap_neq. Qed.

Lemma normalize_tws h : get_heap (normalize h) (tcr_tws_loc T) =
  map anchor (get_heap h (tcr_tws_loc T)).
Proof. exact: get_set_heap_eq. Qed.

Lemma normalize_put h l v : l.1 != (tcr_tws_loc T).1 ->
  normalize (set_heap h l v) = set_heap (normalize h) l v.
Proof.
move=> hl.
have hl' : (tcr_tws_loc T).1 != l.1 by rewrite eq_sym.
by rewrite /normalize get_set_heap_neq // set_heap_commut.
Qed.

Lemma normalize_reserve h ts : normalize (set_heap h (tcr_tws_loc T) ts) =
  set_heap h (tcr_tws_loc T) (map anchor ts).
Proof. by rewrite /normalize get_set_heap_eq set_heap_contract. Qed.

Definition frame_locations := [fmap tcr_pp_loc T;
  stcrp_option.stcr_option_tgts_loc T Mb; tcr_rev_loc; map_loc T; count_loc].

Lemma normalize_frame {A : choiceType} (c : raw_code A)
    (vc : ValidCode frame_locations [interface] c) h :
  Pr_code c (normalize h) = dmargin (tw_pair normalize) (Pr_code c h).
Proof.
apply: (pr_transport_frame normalize frame_locations _ _ c vc h).
- move=> s l hl; apply: normalize_get; fmap_invert hl; by [].
- move=> s l v hl; apply: normalize_put; fmap_invert hl; by [].
Qed.

Lemma overwrite_frame ts {A : choiceType} (c : raw_code A)
    (vc : ValidCode frame_locations [interface] c) h :
  Pr_code c (set_heap h (tcr_tws_loc T) ts) =
  dmargin (tw_pair (fun s => set_heap s (tcr_tws_loc T) ts)) (Pr_code c h).
Proof.
apply: (pr_transport_frame (fun s => set_heap s (tcr_tws_loc T) ts)
  frame_locations _ _ c vc h).
- move=> s l hl; rewrite get_set_heap_neq //; fmap_invert hl; by [].
- move=> s l v hl; rewrite set_heap_commut //; fmap_invert hl; by [].
Qed.

Lemma frame_read_valid x : ValidCode frame_locations [interface] (read_hash T x).
Proof. rewrite /read_hash /rom_read /frame_locations /map_loc; ssprove_valid. Qed.
Lemma frame_seed_valid : ValidCode frame_locations [interface] (get_pp T).
Proof. rewrite /get_pp /frame_locations; ssprove_valid. Qed.
Lemma frame_charge_valid q : ValidCode frame_locations [interface] (rom_charge count_id q).
Proof. rewrite /rom_charge /frame_locations /count_loc; ssprove_valid. Qed.
Lemma frame_search_valid C enc prp pp t m cs :
  ValidCode frame_locations [interface] (search T C Mb enc prp pp t m cs).
Proof. apply: grind_scan.search_valid => x; exact: frame_read_valid. Qed.

End Normalize.
