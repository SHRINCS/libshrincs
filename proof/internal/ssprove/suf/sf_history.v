(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_history

    Provenance for the eager game. A randomizer entry may have come
    from a failed signing attempt. It witnesses a returned envelope only
    when signing the committed digest with the stored keys actually
    yields those bytes. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games scheme instance
  shape bridge.model bridge.adapter leaf.paths digest.games digest.sampling.
From Shrincs.internal.ssprove.suf Require Import games prf_games sf_games.
From mathcomp Require Import word_ssrZ word reals distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope nat_scope.

Definition sf_bound partner cm :=
  shrincs_fxmss_bound_message (shrincs_fxmss_rom_embed_message partner cm).

Lemma sf_bound_inj p p' cm cm' :
  fxmss_sf_message_valid cm -> fxmss_sf_message_valid cm' ->
  sf_bound p cm = sf_bound p' cm' -> cm = cm'.
Proof.
  move=> hv hv' he.
  have hm := shrincs_fxmss_bound_message_inj _ _
    (ltac:(by rewrite /shrincs_fxmss_message_valid shrincs_fxmss_rom_embed_message_valid hv) :
      shrincs_fxmss_message_valid (shrincs_fxmss_rom_embed_message p cm))
    (ltac:(by rewrite /shrincs_fxmss_message_valid shrincs_fxmss_rom_embed_message_valid hv') :
      shrincs_fxmss_message_valid (shrincs_fxmss_rom_embed_message p' cm')) he.
  clear hv hv' he.
  case: cm cm' hm => [ctx m] [ctx' m'] /= [-> ht].
  have hd := congr1 (drop 16) ht.
  rewrite (drop_size_cat m (size_tuple p)) (drop_size_cat m' (size_tuple p')) in hd.
  by rewrite hd.
Qed.

Definition sf_signed_payload P (st : shrincs_fxmss_state)
    (kt : shrincs_fxmss_key_table) (a : shrincs_fxmss_coord) md :=
  shrincs_fxmss_sign P md (shrincs_fxmss_lookup_keys P true st (zeros 16) kt)
    a.2 a.1 st.1.1.1 st.2.1 (uint U8 st.2.2).

(** The additional pre-UD gate only excludes an exact opening of the
    digest committed at this same leaf. *)
Definition sf_distinct P : sf_filter :=
  fun st kt sd a md fsig =>
    ~~ ((getm sd a == Some md) && (sf_signed_payload P st kt a md == Some fsig)).

Definition sf_history P (h : heap) : Prop :=
  match get_heap h shrincs_fxmss_st_loc with
  | None => get_heap h shrincs_fxmss_rt_loc = emptym
  | Some st =>
      forall cm p a r md sg,
        fxmss_sf_message_valid cm ->
        getm (get_heap h shrincs_fxmss_sd_loc) a = Some md ->
        getm (get_heap h shrincs_fxmss_rt_loc) (a, sf_bound p cm) = Some r ->
        digest_sign_result P st (zeros 16) (get_heap h shrincs_fxmss_keys_loc)
          a r md = Some sg ->
        (cm,sg) \in get_heap h shrincs_returned_loc
  end.

Lemma sf_history_empty P : sf_history P empty_heap.
Proof. by rewrite /sf_history !get_empty_heap. Qed.

Definition sf_history_outside (l : Location) : Prop :=
  shrincs_fxmss_st_loc.1 != l.1 /\ shrincs_fxmss_keys_loc.1 != l.1 /\
  shrincs_fxmss_sd_loc.1 != l.1 /\ shrincs_fxmss_rt_loc.1 != l.1 /\
  shrincs_returned_loc.1 != l.1.

Lemma sf_history_put P (l : Location) (v : l) h :
  sf_history_outside l -> sf_history P h -> sf_history P (set_heap h l v).
Proof.
  move=> [h0 [h1 [h2 [h3 h4]]]].
  by rewrite /sf_history !get_set_heap_neq.
Qed.

Lemma sf_history_return P h cm sg :
  sf_history P h ->
  sf_history P (set_heap h shrincs_returned_loc
    ((cm,sg) :: get_heap h shrincs_returned_loc)).
Proof.
  rewrite /sf_history get_set_heap_eq !get_set_heap_neq //.
  case: (get_heap h shrincs_fxmss_st_loc) => [st|] // ih cm' p a r md sg' hv hd hr hs.
  by rewrite inE (ih _ _ _ _ _ _ hv hd hr hs) orbT.
Qed.

Lemma sf_history_gen P h setup pp ks kp kt sd root :
  sf_history P h -> get_heap h shrincs_fxmss_st_loc = None ->
  sf_history P (digest_gen_heap h setup pp ks kp kt sd root).
Proof.
  rewrite /sf_history /digest_gen_heap => hi hs.
  rewrite hs in hi.
  repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []].
  move=> cm p a r md sg _ _.
  by rewrite hi.
Qed.

Definition sf_answer_heap h (cm : shrincs_message) (answer : option shrincs_signature) :=
  if answer is Some sg then
    set_heap h shrincs_returned_loc ((cm,sg) :: get_heap h shrincs_returned_loc)
  else h.

Lemma sf_record_step cm answer h :
  Pr_code (record_return (shrincs_rom_scheme false) cm answer) h =
    dunit (answer,sf_answer_heap h cm answer).
Proof.
  case: answer => [sg|]; rewrite /record_return /sf_answer_heap.
  - by rewrite Pr_code_get Pr_code_put Pr_code_ret.
  - exact: Pr_code_ret.
Qed.

Lemma sf_history_sign P h st ks cm p a r md :
  sf_history P h -> get_heap h shrincs_fxmss_st_loc = Some st ->
  fxmss_sf_message_valid cm ->
  (forall md', getm (get_heap h shrincs_fxmss_sd_loc) a = Some md' -> md' = md) ->
  sf_history P (sf_answer_heap (digest_sign_heap h st a (sf_bound p cm) r md) cm
    (digest_sign_result P st ks (get_heap h shrincs_fxmss_keys_loc) a r md)).
Proof.
  move=> hi hst hv hc.
  rewrite /sf_history hst in hi.
  set answer := digest_sign_result P st ks (get_heap h shrincs_fxmss_keys_loc) a r md.
  have he : answer =
    digest_sign_result P st (zeros 16) (get_heap h shrincs_fxmss_keys_loc) a r md
    by reflexivity.
  rewrite /sf_history /sf_answer_heap /digest_sign_heap.
  case ha: answer => [sg|];
    repeat first [rewrite get_set_heap_eq | rewrite get_set_heap_neq; first by []];
    rewrite hst => cm' p' a' r' md' sg' hv' hd' hr' hs';
    rewrite setmE in hr'.
  - rewrite inE.
    case: eqP hr' => [heq|_] hr'.
    + have ea := congr1 fst heq.
      cbn [fst] in ea.
      have eb := congr1 snd heq.
      have em := sf_bound_inj _ _ _ _ hv' hv eb.
      subst cm' a'.
      have ed := hc _ hd'.
      case: hr' => er.
      subst md' r'.
      rewrite -he ha in hs'.
      by case: hs' => ->; rewrite eqxx.
    + by rewrite (hi _ _ _ _ _ _ hv' hd' hr' hs') orbT.
  - case: eqP hr' => [heq|_] hr'; last exact: hi hv' hd' hr' hs'.
    have ea := congr1 fst heq.
    cbn [fst] in ea.
    subst a'.
    have ed := hc _ hd'.
    case: hr' => er.
    subst md' r'.
    by rewrite -he ha in hs'.
Qed.
