(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_bits

    The two bits have the same completed law outside a terminal win.
    Counting the done flag in the bad event makes it absorbing on every
    heap, including heaps outside the reachable-state invariant. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games schemes.
From Shrincs.internal.ssprove.rom Require Import
  itsr itsr_trace itsr_parser itsr_numeric itsr_checks itsr_queries
  itsr_charged itsr_entries itsr_mixture completion completed_coupling
  completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace itsr_checks itsr_queries
  itsr_charged itsr_entries GRing.Theory Num.Theory Order.POrderTheory itsr_numeric.
#[local] Open Scope ring_scope.
Local Opaque inv_pow2 Gamma.

Module itsr_bits.
Definition itsr_bad h := get_heap h itsr_done_loc && get_heap h won_loc.

Section BitCoupling.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Lemma check_tail_good frozen q x log h : get_heap h itsr_done_loc = true ->
  ndist (bad_pair itsr_bad)
    (completed_run (check_tail F E parse frozen q true x log) h) =
  ndist (bad_pair itsr_bad)
    (completed_run (check_tail F E parse frozen q false x log) h).
Proof.
move=>hd; rewrite /check_tail !completed_run_bind !ndist_dlet.
apply:distr_ext=>z; apply:eq_in_dlet=>//.
move=>[[y|] h1] hy z'; last by [].
cbn [fst snd].
have hd1 := charged_read_get F frozen q x h itsr_done_loc (Some y,h1)
  erefl erefl erefl erefl hy.
rewrite hd in hd1.
rewrite !completed_run_bind !ndist_dlet.
apply:eq_in_dlet=>//.
move=>[[entries|] h2] he z''; last by [].
cbn [fst snd].
have hd2 := entries_get F E parse frozen log h1 itsr_done_loc (Some entries,h2)
  erefl erefl erefl he.
rewrite hd1 in hd2.
cbn [completed_run].
rewrite /ndist !dlet_unit_ext /bad_pair /itsr_bad /=
  get_set_heap_neq // get_set_heap_eq hd2.
case: ((x \notin log) && fsubset (parse x.2 y) entries); by [].
Qed.

Lemma check_good frozen q x h :
  ndist (bad_pair itsr_bad) (completed_run (check_body F E parse frozen q true x) h) =
  ndist (bad_pair itsr_bad) (completed_run (check_body F E parse frozen q false x) h).
Proof.
rewrite /check_body; cbn [completed_run]; rewrite !completed_assert.
case: (~~ get_heap h itsr_done_loc); last by [].
cbn [completed_run]; apply:check_tail_good.
by rewrite get_set_heap_neq // get_set_heap_eq.
Qed.

Lemma oracle_good frozen p q o x h : fhas (I_ITSR_rom F) o ->
  ndist (bad_pair itsr_bad)
    (completed_run (resolve (trace_game F E parse frozen p q true) o x) h) =
  ndist (bad_pair itsr_bad)
    (completed_run (resolve (trace_game F E parse frozen p q false) o x) h).
Proof.
move=>ho; fmap_invert ho.
- by rewrite !query_resolve.
- rewrite !check_resolve; exact:check_good.
- by rewrite !hash_resolve.
Qed.

Lemma oracle_bad_sticky frozen p q b o x : fhas (I_ITSR_rom F) o ->
  completed_preserves (fun h => is_true (itsr_bad h))
    (resolve (trace_game F E parse frozen p q b) o x).
Proof.
move=>ho h hb out hout.
have hd : get_heap h itsr_done_loc = true := (andP hb).1.
fmap_invert ho.
- move: hout; rewrite query_resolve /query_body; cbn [completed_run].
  rewrite completed_assert hd /= =>/in_dunit ->; exact hb.
- move: hout; rewrite check_resolve /check_body; cbn [completed_run].
  rewrite completed_assert hd /= =>/in_dunit ->; exact hb.
- move: hout; rewrite hash_resolve /hash_body; cbn [completed_run].
  rewrite completed_assert hd /= =>/in_dunit ->; exact hb.
Qed.

Lemma tw_id (X : choiceType) (mu : {distr (X * heap) / R}) :
  dmargin (tw_pair id) mu = mu.
Proof.
have he : tw_pair id = (id : X * heap -> X * heap).
{ apply:functional_extensionality=>-[x h]; by []. }
rewrite he dmarginE; apply:distr_ext=>z; exact:dlet_dunit_id.
Qed.

Context (L : Locations) (sepL : fseparate L (itsr_trace.locations F)).

Lemma private_bad_set h l v :
  fhas L l -> itsr_bad (set_heap h l v) = itsr_bad h.
Proof.
move=>hl; have hn := notin_has_separate _ _ _ hl sepL.
move:hn; rewrite /itsr_trace.locations domm_union in_fsetU negb_or
  /itsr_rom.locations /ghost_locations !domm_mkfmap !inE !negb_or /=.
move=>/andP[/and5P[hlog hic hdone hmap hcount]
  /and5P[horig htape hpull hcand hwon]].
have hd : itsr_done_loc.1 != l.1 by rewrite eq_sym.
have hw : won_loc.1 != l.1 by rewrite eq_sym.
by rewrite /itsr_bad (get_set_heap_neq h l v itsr_done_loc hd)
  (get_set_heap_neq h l v won_loc hw).
Qed.

Lemma adaptive_good frozen p q (A : choiceType) (c : raw_code A)
    (vc : ValidCode L (I_ITSR_rom F) c) h :
  ndist (bad_pair itsr_bad)
    (completed_run (code_link c (trace_game F E parse frozen p q true)) h) =
  ndist (bad_pair itsr_bad)
    (completed_run (code_link c (trace_game F E parse frozen p q false)) h).
Proof.
rewrite -[RHS](tw_id [the choiceType of option A]).
apply: (completed_couple (trace_game F E parse frozen p q true)
  (trace_game F E parse frozen p q false) (I_ITSR_rom F) L id itsr_bad
  (fun _ => True) _ _ _ _ _ _ _ _ _ c vc h I).
- by [].
- by [].
- by [].
- exact:private_bad_set.
- by [].
- move=>o x ho h0 _; rewrite tw_id; exact:oracle_good.
- by [].
- exact:oracle_bad_sticky.
- exact:oracle_bad_sticky.
Qed.
End BitCoupling.

Lemma mixture_good p q L
    (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf)) A c
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c) :
  ndist (bad_pair itsr_bad) (frozen_tape_run p q true A c) =
  ndist (bad_pair itsr_bad) (frozen_tape_run p q false A c).
Proof.
rewrite /frozen_tape_run !ndist_dlet; apply:eq_dlet=>z.
exact: adaptive_good shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_parse
  L sepL true p q A c vc _.
Qed.

Lemma mixture_good_event p q L
    (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf)) (A : choiceType) c
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c)
    (E : pred (option A * heap)) :
  \P_[frozen_tape_run p q true A c] [predI E & predC (bad_pair itsr_bad)] =
  \P_[frozen_tape_run p q false A c] [predI E & predC (bad_pair itsr_bad)].
Proof.
have hg out : [predI E & predC (bad_pair itsr_bad)] out -> ~~ bad_pair itsr_bad out.
{ by move=>/andP[_ hh]. }
rewrite -(pr_ndist _ _ (frozen_tape_run p q true A c) _ hg).
rewrite -(pr_ndist _ _ (frozen_tape_run p q false A c) _ hg).
by rewrite (mixture_good p q L sepL A c vc).
Qed.

Lemma mixture_bits_bound p d L
    (sepL : fseparate L (itsr_trace.locations shrincs_itsr_khf)) (A : choiceType) c
    (vc : ValidCode L (I_ITSR_rom shrincs_itsr_khf) c)
    (E : pred (option A * heap)) :
  `|\P_[frozen_tape_run p d.+1 true A c] E -
    \P_[frozen_tape_run p d.+1 false A c] E| <=
    d.+1%:R * Gamma 10 p + Pull d p.
Proof.
apply: (le_trans (y := \P_[frozen_tape_run p d.+1 false A c] (bad_pair itsr_bad))).
- apply:completed_good_bound; try exact:frozen_tape_weight.
  + have hg := mixture_good_event p d.+1 L sepL A c vc predT.
    exact hg.
  + exact: mixture_good_event p d.+1 L sepL A c vc E.
- apply: (le_trans (y := \P_[frozen_tape_run p d.+1 false A c]
    (fun out => get_heap out.2 won_loc))).
  + apply:subset_pr=>out /andP[_ hw]; exact hw.
  + exact: frozen_tape_win_bound p d false L sepL A c vc.
Qed.
End itsr_bits.
