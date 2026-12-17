(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.picked

    The OpenPRE game and the selector are unchanged. The selector only
    needs an unqueried ITSR pair. Its message can already be in the
    attempt log, even at the same FORS address. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.sample_seq
  toolkit.relational_rules games.open_pre.
From Shrincs.internal.ssprove.lib Require Import games.open_pre_average
  games.open_pre_events games.open_pre_defer.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.wots model.merkle model.xmss bridge.model games bridge.table
  fors.coverage fors.cover fors.sim_keys fors.sim_data fors.sim_sign
  fors.sim_sample fors.sim fors.sim_inv fors.sim_gen fors.sim_open
  sampling.th_form fors.leaf_hop fors.classes fors.sim_sign_rel fors.parse
  fors.itsr fors.sim_link model.fors model.hypertree model.signature
  hypertree.forgery bridge.digest bridge.digits bridge.verify instance
  fors.cover_hop.
From Shrincs.internal.ssprove.slh Require Import fors.sim_final sampling.filter.
From Shrincs.internal.ssprove.suf.sl Require Import router provenance cases.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Local Opaque slh_wots_sched slh_fors_sched slh_fors_ts slh_secret_schedule
  slh_fors_instance_count expn.

Definition slh_pair_ok (keys : shrincs_slh_secret_table) (pk : slh_public_key)
    cand (ilog : seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf)) :=
  pk.2 = slh_model_root pk.1 keys -> slh_itsr_input pk cand \notin ilog.

Definition slh_cover_pair cand h :=
  match get_heap h slh_state_loc with
  | Some (keys, pk) => slh_pair_ok keys pk cand (get_heap h slh_itsr_log_loc)
  | None => True
  end.

Definition slh_sim_pair cand h :=
  match get_heap h sim_state_loc with
  | Some (kW, (_, pk)) =>
      slh_pair_ok (slh_keys kW (get_heap h open_pre.targets_loc)) pk cand
        (get_heap h slh_itsr_log_loc)
  | None => True
  end.

Lemma slh_cover_pair_sim h0 h1 cand :
  sim_inv (h0, h1) -> slh_cover_pair cand h0 = slh_sim_pair cand h1.
Proof.
  move=> hi.
  have hi' := hi.
  rewrite /sim_inv in hi'.
  case: hi' => [_ [_ [_ [_ [_ [hilog _]]]]]].
  rewrite /slh_cover_pair /slh_sim_pair hilog.
  case hs: (get_heap h0 slh_state_loc) => [[keys pk]|].
  - have [kW [ys [ht hk _ _ _]]] := sim_state_some h0 h1 keys pk hi hs.
    by rewrite ht hk.
  - by rewrite (sim_state_none _ _ hi hs).
Qed.

(** A revealed leaf with its honest image hits the committed target.
    This fact is independent of the freshness test and the prefix. *)
Lemma slh_revealed_target kW xs pk cand P :
  size kW = size slh_wots_sched ->
  size xs = size slh_fors_sched ->
  slh_honest_leaves (slh_keys kW xs, pk) cand ->
  P \in slh_forged_pairs pk cand.1 cand.2 ->
  P.1 < size xs /\
    th_eval sim_T pk.1 (slh_fors_slot_tweak P.1) (shrincs_fors_dspr_encode P.2) =
    th_eval sim_T pk.1 (slh_fors_slot_tweak P.1)
      (shrincs_fors_dspr_encode (nth (zeros 16) xs P.1)).
Proof.
  move=> hw hx [a [idx [fs [hp hl]]]] hP.
  have hm := map_f (fun p : nat * bytes 16 => p.1) hP.
  rewrite (slh_forged_pairs_slots _ _ _ _ _ _ hp) in hm.
  split.
  - rewrite hx size_slh_fors_sched.
    exact: allP (slh_sign_slots_lt _ _ _) _ hm.
  - rewrite /slh_forged_pairs hp in hP.
    case/mapP: hP => j _ he.
    have [h0 [h1 h2]] := slh_fors_parse_range _ _ _ _ _ _ hp.
    set (i := shrincs_slh_fors_index idx j) in he.
    have hi : i < slh_fors_span := slh_fors_index_lt idx j.
    have [ht hu] := slh_flat_slot a i h0 h2 hi.
    have hI : (a.1.2 * 2 ^ slh_xmss_height + a.2)%nat < slh_fors_instance_count.
    { rewrite slh_fors_instance_count_eq /=. exact: slh_idx_lt_gen h1 h2. }
    have hsec := slh_keys_fors_secret kW xs _ i hw hx hI hi.
    rewrite (slh_fors_inst_flat a h0 h2) in hsec.
    rewrite !slh_th_slot (congr1 fst he) (congr1 snd he).
    cbn [fst snd].
    rewrite ht hu (hl j).
    change (shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a 0 i)
      [:: slh_fors_secret (slh_keys kW xs) a i] =
      shrincs_slh_sha256_hash pk.1 (shrincs_slh_fors_address a 0 i)
      [:: nth (zeros 16) xs (slh_fors_leaf_flat a i)]).
    by rewrite hsec.
Qed.

Lemma fors_success_pair (acc : slh_acc_fn) cand h :
  (forall st log c, st.2.2 = slh_model_root st.2.1 st.1 ->
    acc st log c -> slh_honest_leaves st c) ->
  fors_event acc cand h -> fors_ready h -> slh_sim_pair cand h ->
  exo_event sim_T shrincs_fors_dspr_encode slh_fors_ts
    (fun s _ => psi_succ sim_T shrincs_fors_dspr_encode s)
    (fors_pick cand h, h).
Proof.
  move=> hacc hev [kW [ys [pk [hs hsome]]]] hpair.
  rewrite /fors_event hs in hev.
  case/and4P: hev => _ _ hac hnw.
  rewrite /slh_sim_pair hs /slh_pair_ok in hpair.
  rewrite /sim_some hs in hsome.
  case: hsome => [_ [_ [hw [hx [_ [hp [hi [hr [hd [hroot [hsub [_ hctx]]]]]]]]]]]].
  have hh := hacc (slh_keys kW (get_heap h open_pre.targets_loc), pk) _ _ hroot hac.
  have [a [idx [fs [hparse _]]]] := hh.
  have hm : all (fun e => (e.2.1 == pk.1) && (e.2.2.1 == pk.2))
      (get_heap h slh_itsr_log_loc).
  { apply/allP => e he.
    have [cm _ [heq _]] := hctx e he.
    by rewrite heq /slh_itsr_message /= !eqxx. }
  have ho := slh_uncovered_slot_pair pk _ cand.1 cand.2 a idx fs hm
    (hpair hroot) hparse hnw.
  have [hm' hn] := slh_pick_spec _ _ _ _ ho.
  have [hlt ht] := slh_revealed_target _ _ _ _ _ hw hx hh hm'.
  set P := slh_pick _ _ _ _ in hm' hn hlt ht.
  have hno : P.1 \notin get_heap h open_pre.opened_loc.
  { apply/negP => hin. exact: (negP hn (hsub _ hin)). }
  have hread := target_at_slot _ _ (etrans hx (esym slh_fors_ts_size_sched)) hlt.
  rewrite /exo_event /exo /fors_pick hs /= hp hread.
  have hc : [&& ~~ get_heap h open_pre.done_loc,
      get_heap h open_pre.initialized_loc, get_heap h open_pre.revealed_loc &
      P.1 \notin get_heap h open_pre.opened_loc].
  { by rewrite hd hi hr. }
  rewrite hc.
  exact (introT eqP ht).
Qed.
