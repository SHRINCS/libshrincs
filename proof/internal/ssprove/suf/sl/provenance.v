(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sl.provenance

    On the stateless route SAME permits a previously signed message. The
    router can forget the attempt condition once it has excluded returned
    bytes. If both decoded signature components agree with the signer, a
    logged ITSR pair would then give an exact replay, including the format
    byte. This argument uses neither uniqueness of sampled randomizers
    nor injectivity of the digest. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.fxmss Require Import bridge.model.
From Shrincs.internal.ssprove.shrincs Require Import router.split.
From Shrincs.internal.ssprove.slh Require Import params model.address
  model.fors model.hypertree model.signature bridge.table games
  wots.pk_hop fors.coverage fors.cover fors.parse fors.leaf_hop fors.sim_sign
  fors.sim_inv fors.sim_final.
From Shrincs.internal.ssprove.rom Require Import smud_invariant.
From Shrincs.internal.ssprove.suf Require Import games.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.

(* ------------------------------------------------------------------ *)
(** ** Successful returns at the router *)

Definition shrincs_sl_returns (sf_root : bytes 16)
    (returned : seq (shrincs_message * shrincs_signature)) :
    seq (slh_message * slh_signature) :=
  [seq (shrincs_fxmss_rom_embed_message sf_root p.1, behead p.2)
    | p <- returned & shrincs_stateless_route p.2].

Lemma shrincs_sl_returns_cons sf_root cm sg returned :
  shrincs_sl_returns sf_root ((cm, uint U8 FXMSS_HEIGHT :: sg) :: returned) =
  (shrincs_fxmss_rom_embed_message sf_root cm, sg) ::
    shrincs_sl_returns sf_root returned.
Proof. by rewrite /shrincs_sl_returns /= eqxx. Qed.

Lemma shrincs_sl_returns_mem sf_root cm sg returned :
  shrincs_stateless_route sg ->
  ((shrincs_fxmss_rom_embed_message sf_root cm, behead sg) \in
    shrincs_sl_returns sf_root returned) = ((cm, sg) \in returned).
Proof.
  case: sg => [|indicator sg] //= /eqP ->.
  apply/idP/idP.
  - move/mapP => [[cm' sg']].
    rewrite mem_filter => /andP [hr hin] he.
    have hc := @shrincs_fxmss_rom_embed_message_inj sf_root cm cm'
      (congr1 fst he).
    have hsg : sg = behead sg' := congr1 snd he.
    subst cm'.
    clear he.
    case: sg' hr hin hsg => [|indicator' sg'] //= /eqP -> hin ->.
    exact hin.
  - move=> hin.
    apply/mapP; exists (cm, uint U8 FXMSS_HEIGHT :: sg) => //.
    by rewrite mem_filter /= eqxx.
Qed.

Lemma shrincs_sl_forwarded_fresh hedged sf_root attempts returned cm sg :
  shrincs_stateless_route sg ->
  same_fresh (shrincs_rom_scheme hedged) attempts returned (cm, sg) ->
  (shrincs_fxmss_rom_embed_message sf_root cm, behead sg) \notin
    shrincs_sl_returns sf_root returned.
Proof.
  move=> hr /andP [_ hf].
  by rewrite shrincs_sl_returns_mem.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Byte equality from the components of a parsed signature *)

Definition slh_decode_ht (sg : slh_signature) :=
  shrincs_slh_decode_hypertree
    (slice sg (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE).

Lemma slh_parse_bytes pk cm sg a idx fs :
  slh_fors_parse pk cm sg = Some (a, idx, fs) ->
  sg = slice sg 0 16 ++ shrincs_slh_encode_fors fs ++
    shrincs_slh_encode_hypertree (slh_decode_ht sg).
Proof.
  rewrite /slh_fors_parse.
  case: (size cm.1 <= 255) => //.
  cbv zeta.
  case hc: ((size sg == SPHX_SIGNATURE_SIZE) && _) => //.
  case: (slh_dsa_digest_message _ _ _ _) => [[digest tree] leaf].
  move=> [_ _ <-].
  have /andP [/eqP hs _] := hc.
  rewrite /slh_decode_ht shrincs_slh_encode_decode_fors
    shrincs_slh_encode_decode_hypertree catA.
  rewrite -slice_cat -slice_cat.
  by rewrite -/SPHX_SIGNATURE_SIZE -hs slice_size_seq.
Qed.

Lemma slh_parse_replay keys pk cm sg a idx fs :
  slh_fors_parse pk cm sg = Some (a, idx, fs) ->
  fs = shrincs_slh_fors_sign shrincs_slh_table pk.1 keys a idx ->
  slh_decode_ht sg = shrincs_slh_hypertree_sign shrincs_slh_table pk.1
    keys (a.1.2 * 2 ^ slh_xmss_height + a.2)
    (shrincs_slh_fors_public shrincs_slh_table pk.1 keys a) ->
  sg = slh_model_sign keys pk cm (slice sg 0 16).
Proof.
  move=> hp hf hh.
  have [ha hi] := slh_parse_coord _ _ _ _ _ _ hp.
  rewrite {1}(slh_parse_bytes _ _ _ _ _ _ hp) hf hh ha hi.
  rewrite /slh_model_sign /slh_sign_coord /slh_sign_indices.
  case: (slh_dsa_digest_message _ _ _ _) => [[digest tree] leaf].
  by rewrite shrincs_slh_fors_correct.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The ITSR log and successful signatures *)

(** Only cache misses append to [ilog]. Every such entry must have a
    successful answer, even if several requests yield the same pair. *)
Definition slh_itsr_returns (keys : shrincs_slh_secret_table)
    (pk : slh_public_key) (returned : seq (slh_message * slh_signature))
    (ilog : seq (kh_K shrincs_itsr_khf * kh_M shrincs_itsr_khf)) : Prop :=
  forall e, e \in ilog ->
    exists cm, [/\ slh_message_valid cm, e.2 = slh_itsr_message pk cm &
      (cm, slh_model_sign keys pk cm e.1) \in returned].

Lemma slh_itsr_returns_empty keys pk returned :
  slh_itsr_returns keys pk returned [::].
Proof. by move=> e; rewrite in_nil. Qed.

Lemma slh_itsr_returns_subset keys pk returned returned' ilog :
  {subset returned <= returned'} ->
  slh_itsr_returns keys pk returned ilog ->
  slh_itsr_returns keys pk returned' ilog.
Proof.
  move=> hsub hret e he.
  have [cm [hv hm hin]] := hret e he.
  exists cm; split => //.
  exact: hsub.
Qed.

Lemma slh_itsr_returns_fresh keys pk returned ilog cm R :
  slh_message_valid cm ->
  slh_itsr_returns keys pk returned ilog ->
  slh_itsr_returns keys pk ((cm, slh_model_sign keys pk cm R) :: returned)
    (rcons ilog (R, slh_itsr_message pk cm)).
Proof.
  move=> hv hret e.
  rewrite mem_rcons in_cons => /orP [/eqP ->|he].
  - exists cm; split => //.
    by rewrite in_cons eqxx.
  - apply: (slh_itsr_returns_subset _ _ _ _ _ _ hret e he).
    by move=> p hp; rewrite in_cons hp orbT.
Qed.

Lemma slh_itsr_logged_return keys pk returned ilog cm R :
  slh_itsr_returns keys pk returned ilog ->
  size cm.1 <= 255 ->
  (R, slh_itsr_message pk cm) \in ilog ->
  (cm, slh_model_sign keys pk cm R) \in returned.
Proof.
  move=> hret hc hin.
  have [cm' [/andP [hc' _] he hmem]] := hret _ hin.
  by rewrite (slh_itsr_message_inj pk cm cm' hc hc' he).
Qed.

(** The EU argument obtains ITSR freshness from an unsigned message.
    Here a repeated message is allowed, and the two component equalities
    discharge the exact replay case. *)
Lemma slh_itsr_pair_fresh keys pk returned ilog cm sg a idx fs :
  slh_itsr_returns keys pk returned ilog ->
  (cm, sg) \notin returned ->
  slh_fors_parse pk cm sg = Some (a, idx, fs) ->
  fs = shrincs_slh_fors_sign shrincs_slh_table pk.1 keys a idx ->
  slh_decode_ht sg = shrincs_slh_hypertree_sign shrincs_slh_table pk.1
    keys (a.1.2 * 2 ^ slh_xmss_height + a.2)
    (shrincs_slh_fors_public shrincs_slh_table pk.1 keys a) ->
  slh_itsr_input pk (cm, sg) \notin ilog.
Proof.
  move=> hret hf hp hfs hht.
  have hs : size cm.1 <= 255.
  { by move: hp; rewrite /slh_fors_parse; case: (size cm.1 <= 255). }
  apply/negP => hin.
  move/negP: hf; apply.
  rewrite (slh_parse_replay _ _ _ _ _ _ _ hp hfs hht).
  exact: slh_itsr_logged_return hret hs hin.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Provenance after one call to the signing oracle *)

Definition slh_add_return (cm : slh_message) (answer : option slh_signature)
    (returned : seq (slh_message * slh_signature)) :=
  if answer is Some sg then (cm, sg) :: returned else returned.

Lemma slh_cover_sign_returns hedged q_s cm h keys pk returned out :
  get_heap h slh_state_loc = Some (keys, pk) ->
  slh_itsr_returns keys pk returned (get_heap h slh_itsr_log_loc) ->
  out \in dinsupp (Pr_code
    (slh_sign_with (slh_cover_fresh q_s) hedged q_s cm) h) ->
  get_heap out.2 slh_state_loc = Some (keys, pk) /\
  slh_itsr_returns keys pk (slh_add_return cm out.1 returned)
    (get_heap out.2 slh_itsr_log_loc).
Proof.
  move=> hst hr.
  rewrite /slh_sign_with Pr_code_get hst Pr_code_get.
  case: (get_heap h slh_done_loc); first
    by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  rewrite Pr_code_get.
  case: (get_heap h slh_count_loc < q_s); last
    by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
  rewrite Pr_code_put Pr_code_get Pr_code_put.
  case hv: (slh_message_valid cm); last first.
  { (* Refusal adds only an attempt. *)
    rewrite Pr_code_ret => /in_dunit ->.
    by rewrite /= !get_set_heap_neq. }
  have hs : ValidCode emptym [interface]
      (if hedged then (dBytes 16 : raw_code (bytes 16)) else ret pk.1).
  { by case: hedged; ssprove_valid. }
  rewrite (Pr_code_fst hs) => /dinsupp_dlet [random _].
  rewrite -in_dinsupp Pr_code_get.
  case: (getm _ _) => [R|].
  - (* A cache hit preserves the ITSR log. *)
    rewrite Pr_code_ret => /in_dunit ->.
    rewrite /= !get_set_heap_neq //.
    split; first exact hst.
    apply: slh_itsr_returns_subset hr.
    by move=> p hp; rewrite in_cons hp orbT.
  - (* Only a fresh randomizer causes an IQUERY. *)
    rewrite bind_assoc Pr_code_bind => /dinsupp_dlet [[R h']].
    rewrite /slh_cover_fresh Pr_code_get.
    case: (get_heap _ itsr.itsr_done_loc); first
      by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
    rewrite Pr_code_get.
    case: (get_heap _ itsr.itsr_count_loc < q_s); last
      by rewrite Pr_code_fail in_dinsupp dnullE eqxx.
    rewrite Pr_code_put => /stateless_support [r].
    rewrite Pr_code_get Pr_code_put Pr_code_ret => /in_dunit [-> ->].
    rewrite -in_dinsupp Pr_code_put Pr_code_ret => /in_dunit ->.
    cbn [fst snd slh_add_return getSome].
    repeat first [rewrite get_set_heap_eq |
      rewrite get_set_heap_neq; first reflexivity].
    split; first exact hst.
    exact: slh_itsr_returns_fresh hv hr.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Uncovered FORS slots *)

(** Flattening a leaf coordinate does not make an unopened leaf look
    opened. The range needed for injectivity holds on every digest. *)
Lemma slh_itsr_slot_logged R m c ilog :
  c \in slh_itsr_opened R m ->
  c.1 * slh_fors_span + c.2 \in slh_ilog_slots ilog ->
  c \in flatten [seq slh_itsr_opened e.1 e.2 | e <- ilog].
Proof.
  move=> hc /flatten_mapP [e he /mapP [c' hc' heq]].
  have [h1 h2] := slh_slot_inj _ _ _ _
    (slh_itsr_opened_lt _ _ _ hc) (slh_itsr_opened_lt _ _ _ hc') heq.
  apply/flatten_mapP; exists e => //.
  by rewrite (injective_projections c c' h1 h2).
Qed.

(** The coverage step of [slh_uncovered_slot] only needs a fresh pair.
    The public key condition is shared by the simulator and the router. *)
Lemma slh_uncovered_slot_pair pk ilog cm sg a idx fs :
  all (fun e => (e.2.1 == pk.1) && (e.2.2.1 == pk.2)) ilog ->
  slh_itsr_input pk (cm, sg) \notin ilog ->
  slh_fors_parse pk cm sg = Some (a, idx, fs) ->
  ~~ itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g ilog
    (slh_itsr_input pk (cm, sg)) ->
  exists2 sm, sm \in slh_forged_pairs pk cm sg &
    sm.1 \notin slh_ilog_slots ilog.
Proof.
  move=> hpk hf hp.
  rewrite (slh_itsr_win_opened ilog (slh_itsr_input pk (cm, sg)) hpk)
    hf andTb => /allPn [c hc hnot].
  have hs : c.1 * slh_fors_span + c.2 \in
      slh_sign_slots (slice sg 0 16) pk cm.
  { rewrite slh_sign_slots_itsr.
    by apply/mapP; exists c. }
  rewrite -(slh_forged_pairs_slots _ _ _ _ _ _ hp) in hs.
  have /mapP [sm hin he] := hs.
  exists sm => //.
  rewrite -he.
  apply/negP => hslot.
  exact: (negP hnot (slh_itsr_slot_logged _ _ _ _ hc hslot)).
Qed.

(** In the branch where both decoded components are honest, either the
    candidate wins ITSR or the OpenPRE selector finds an unopened slot.
    The input log here contains full SHRINCS signatures from both paths. *)
Lemma shrincs_sl_same_coverage hedged sf_root attempts returned cm signature
    keys pk ilog a idx fs :
  let m := shrincs_fxmss_rom_embed_message sf_root cm in
  let sg := behead signature in
  let pick := slh_pick pk m sg (slh_ilog_slots ilog) in
  shrincs_stateless_route signature ->
  same_fresh (shrincs_rom_scheme hedged) attempts returned (cm, signature) ->
  slh_itsr_returns keys pk (shrincs_sl_returns sf_root returned) ilog ->
  slh_fors_parse pk m sg = Some (a, idx, fs) ->
  fs = shrincs_slh_fors_sign shrincs_slh_table pk.1 keys a idx ->
  slh_decode_ht sg = shrincs_slh_hypertree_sign shrincs_slh_table pk.1
    keys (a.1.2 * 2 ^ slh_xmss_height + a.2)
    (shrincs_slh_fors_public shrincs_slh_table pk.1 keys a) ->
  itsr.itsr_win shrincs_itsr_khf shrincs_itsr_entry shrincs_itsr_g ilog
    (slh_itsr_input pk (m, sg)) \/
  (pick \in slh_forged_pairs pk m sg /\ pick.1 \notin slh_ilog_slots ilog).
Proof.
  move=> m sg pick hr hs hret hp hfs hht.
  have hf := shrincs_sl_forwarded_fresh hedged sf_root attempts returned
    cm signature hr hs.
  have hpair := slh_itsr_pair_fresh _ _ _ _ _ _ _ _ _ hret hf hp hfs hht.
  case hw: (itsr.itsr_win _ _ _ _ _); first by left.
  right.
  apply: slh_pick_spec.
  apply: (slh_uncovered_slot_pair _ _ _ _ _ _ _ _ hpair hp); last by rewrite hw.
  apply/allP => e he.
  have [cm' [_ hm _]] := hret e he.
  by rewrite hm /slh_itsr_message /= !eqxx.
Qed.
