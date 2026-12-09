(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_raw_query

    At p<=1 every admitted query starts from an empty reservation list.
    Raw tweaks and anchors therefore have identical admission behavior;
    None is preserved as an abort, without conditioning on search success. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs.internal.ssprove.lib.toolkit Require Import probability.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_transport grind_normalize.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr.
#[local] Open Scope package_scope.

Local Opaque stcrp_option_rom.get_pp stcrp_rom.get_pp
  stcrp_option_rom.search stcrp_rom.search.

Section Query.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat).
Context (hp : (p <= 1)%nat).

Lemma single_query_empty ts : (size ts < p)%nat -> ts = [::] :> seq (th_T T).
Proof.
move=> hs.
apply: size0nil.
have hl := leq_trans hs hp.
by move: hl; rewrite ltnS leqn0 => /eqP.
Qed.

Lemma raw_query_transfer h t m :
  Pr_code (found ← stcrp_option_rom.query_body T C Mb anchor enc prp cap p t m ;;
    match found with Some yi => ret yi | None => fail end)
    (normalize T anchor h) =
  dmargin (tw_pair (normalize T anchor))
    (Pr_code (stcrp_rom.query_body T C Mb enc prp cap p t m) h).
Proof.
rewrite /stcrp_option_rom.query_body /stcrp_rom.query_body raw_seed_same.
cbn [bind].
rewrite !pr_assert [LHS]Pr_code_bind !pr_assert.
case hc: (C t); last by rewrite dlet_null_ext dmarginE dlet_null_ext.
rewrite !Pr_code_get normalize_get // !pr_assert.
case hr: (~~ get_heap h tcr_rev_loc);
  last by rewrite dlet_null_ext dmarginE dlet_null_ext.
rewrite !Pr_code_get normalize_tws size_map !pr_assert.
case hcap: (size (get_heap h (tcr_tws_loc T)) < p)%nat;
  last by rewrite dlet_null_ext dmarginE dlet_null_ext.
have htws := single_query_empty _ hcap.
rewrite htws /=.
rewrite !Pr_code_put /normalize htws /= set_heap_contract.
rewrite !Pr_code_bind
  (overwrite_frame T Mb [:: anchor t] _ (frame_seed_valid T Mb) h)
  dlet_dmargin_ext dmargin_dlet_ext dlet_dlet_ext.
apply: eq_dlet => -[pp s].
cbn [tw_pair fst snd].
rewrite raw_search_same.
rewrite !Pr_code_bind
  (overwrite_frame T Mb [:: anchor t] _
    (frame_search_valid T Mb C enc prp pp t m (iota 0 cap)) s)
  dlet_dmargin_ext dmargin_dlet_ext dlet_dlet_ext.
apply: eq_dlet => -[[[y i]|] s'].
- cbn [tw_pair fst snd].
  rewrite !Pr_code_get get_set_heap_neq // !Pr_code_put !Pr_code_ret
    dlet_unit_ext Pr_code_ret dmarginE dlet_unit_ext /tw_pair /=.
  rewrite get_set_heap_eq /= set_heap_contract.
  by rewrite set_heap_commut.
- cbn [tw_pair fst snd].
  by rewrite Pr_code_ret dlet_unit_ext !Pr_code_fail dmarginE dlet_null_ext.
Qed.

End Query.
