(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.sf_games

    The stateful router checks the full returned-pair predicate on the
    original bytes. Its FXMSS backend therefore permits attempted messages.
    Keep the EU prefixes and parameterize the terminal test so this change
    can pass through reprogramming, digest filtering and tree extraction. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.fxmss Require Import params games scheme instance
  repro.games digest.filtered.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Definition sf_freshness : Type :=
  seq shrincs_fxmss_message -> shrincs_fxmss_message -> shrincs_fxmss_bytes -> bool.

Definition sf_forwarded : sf_freshness := fun _ _ _ => true.

Definition sf_filter : Type :=
  shrincs_fxmss_state -> shrincs_fxmss_key_table -> shrincs_fxmss_digest_table ->
    shrincs_fxmss_coord -> bytes 32 -> shrincs_fxmss_bytes -> bool.

Definition sf_all : sf_filter := fun _ _ _ _ _ _ => true.

(** The EU digest exception for the recorded randomizer remains essential
    when the candidate reuses the exact signing input. *)
Definition sf_check (P : shrincs_fxmss_params) (fresh : sf_freshness)
    (filter : bool) (keep : sf_filter)
    (query : shrincs_fxmss_hmsg_input -> raw_code (bytes 32))
    (cm : shrincs_fxmss_message) (sg : shrincs_fxmss_bytes) : raw_code 'bool :=
  st ← getSome shrincs_fxmss_st_loc ;;
  done ← get shrincs_fxmss_done_loc ;;
  #assert ~~ done ;;
  #put shrincs_fxmss_done_loc := true ;;
  lg ← get shrincs_fxmss_log_loc ;;
  kt ← get shrincs_fxmss_keys_loc ;;
  sd ← get shrincs_fxmss_sd_loc ;;
  rt ← get shrincs_fxmss_rt_loc ;;
  if shrincs_fxmss_message_valid cm then
    match shrincs_sf_parse sg with
    | Some (h, r, i, fsig) =>
        let a := (h, i) in
        let pp := st.1.1.1 in
        let bm := shrincs_fxmss_bound_message cm in
        md ← query (r, ((pp, st.1.2), (a, bm))) ;;
        ret (shrincs_fxmss_verify P pp st.1.2 a fsig md &&
          fresh lg cm sg &&
          (if filter then ~~ ((md \in codomm sd) && (getm rt (a, bm) != Some r))
           else true) &&
          keep st kt sd a md fsig)
    | None => ret false
    end
  else ret false.

Lemma sf_check_valid P fresh filter keep I query cm sg :
  (forall x, ValidCode shrincs_fxmss_locs I (query x)) ->
  ValidCode shrincs_fxmss_locs I (sf_check P fresh filter keep query cm sg).
Proof.
  move=> hq.
  rewrite /sf_check.
  ssprove_valid.
Qed.

(** Replace only FORGE, preserving the locations and the other three
    oracles of a game or reduction. *)
Section Service.
Context (I : Interface) (G : package I I_forge)
  (forge : shrincs_fxmss_message -> shrincs_fxmss_bytes -> raw_code 'bool)
  (vf : forall cm sg, ValidCode (loc G) I (forge cm sg)).

Definition sf_service : package I I_forge.
Proof.
  notypeclasses refine [package loc G;
    [ shrincs_fxmss_op_gen ] : { shrincs_fxmss_setup ~> bytes 48 } (sp) {
      resolve G (mkopsig shrincs_fxmss_op_gen shrincs_fxmss_setup (bytes 48)) sp };
    [ shrincs_fxmss_op_sign ] :
        { shrincs_fxmss_message ~> 'option shrincs_fxmss_bytes } (cm) {
      resolve G (mkopsig shrincs_fxmss_op_sign shrincs_fxmss_message
        ('option shrincs_fxmss_bytes)) cm };
    [ shrincs_fxmss_op_hash ] :
        { shrincs_fxmss_hmsg_input ~> 'option (bytes 32) } (x) {
      resolve G (mkopsig shrincs_fxmss_op_hash shrincs_fxmss_hmsg_input
        ('option (bytes 32))) x };
    [ shrincs_fxmss_op_forge ] :
        { shrincs_fxmss_message × shrincs_fxmss_bytes ~> 'bool } '(cm,sg) {
      forge cm sg }
  ].
  repeat eapply valid_package_cons.
  - exact: valid_empty_package.
  - by move=> [cm sg]; apply: vf.
  - move=> x.
    apply: (valid_resolve _ _ _ _ (mkopsig shrincs_fxmss_op_hash
      shrincs_fxmss_hmsg_input ('option (bytes 32))) x (pack_valid G)).
    fmap_solve.
  - move=> cm.
    apply: (valid_resolve _ _ _ _ (mkopsig shrincs_fxmss_op_sign
      shrincs_fxmss_message ('option shrincs_fxmss_bytes)) cm (pack_valid G)).
    fmap_solve.
  - move=> sp.
    apply: (valid_resolve _ _ _ _ (mkopsig shrincs_fxmss_op_gen
      shrincs_fxmss_setup (bytes 48)) sp (pack_valid G)).
    fmap_solve.
Defined.

Lemma sf_genE sp :
  resolve sf_service (mkopsig shrincs_fxmss_op_gen shrincs_fxmss_setup (bytes 48)) sp =
  resolve G (mkopsig shrincs_fxmss_op_gen shrincs_fxmss_setup (bytes 48)) sp.
Proof. by rewrite /sf_service /resolve /= coerce_kleisliE. Qed.

Lemma sf_signE cm :
  resolve sf_service (mkopsig shrincs_fxmss_op_sign shrincs_fxmss_message
    ('option shrincs_fxmss_bytes)) cm =
  resolve G (mkopsig shrincs_fxmss_op_sign shrincs_fxmss_message
    ('option shrincs_fxmss_bytes)) cm.
Proof. by rewrite /sf_service /resolve /= coerce_kleisliE. Qed.

Lemma sf_hashE x :
  resolve sf_service (mkopsig shrincs_fxmss_op_hash shrincs_fxmss_hmsg_input
    ('option (bytes 32))) x =
  resolve G (mkopsig shrincs_fxmss_op_hash shrincs_fxmss_hmsg_input
    ('option (bytes 32))) x.
Proof. by rewrite /sf_service /resolve /= coerce_kleisliE. Qed.

Lemma sf_forgeE cm sg :
  resolve sf_service shrincs_fxmss_forge_op (cm,sg) = forge cm sg.
Proof. by rewrite /sf_service /resolve /= coerce_kleisliE. Qed.

End Service.

Definition sf_local_check P fresh filter keep :=
  sf_check P fresh filter keep (shrincs_fxmss_lookup P).

Lemma sf_local_check_valid P fresh filter keep I cm sg :
  ValidCode shrincs_fxmss_locs I (sf_local_check P fresh filter keep cm sg).
Proof. apply: sf_check_valid; exact: shrincs_fxmss_lookup_valid. Qed.

(** The EU randomized and reprogrammed games with a common terminal
    predicate. The real side alone suffices for canonical success. *)
Definition sf_randomized P Q fresh :=
  sf_service _ (G_forge_randomized P Q true)
    (sf_local_check P fresh false sf_all)
    (sf_local_check_valid P fresh false sf_all _).

Definition sf_reprogrammed P Q fresh :=
  sf_service _ (G_forge_reprogrammed P Q true)
    (sf_local_check P fresh false sf_all)
    (sf_local_check_valid P fresh false sf_all _).

(** Eager digest assignment, with [filter] selecting the collision test.
    [keep] can inspect the complete parsed payload and the committed table. *)
Definition sf_preassigned P Q fresh filter keep :=
  sf_service _ (G_forge_digest_filtered P Q true)
    (sf_local_check P fresh filter keep)
    (sf_local_check_valid P fresh filter keep _).
