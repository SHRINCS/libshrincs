(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.nominal_extra

    Freshen an adversary away from both games and additional proof-only
    locations. The public game's footprint and interface stay unchanged. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Lemma adv_nom_ind_extra (G G' A : nom_package) I (extra : Locations)
    (P : Axioms.R -> Type) :
  (forall (A' : raw_package) LA,
    ValidPackage LA I A_export A' -> val A ≡ A' ->
    fseparate LA (loc G) -> fseparate LA (loc G') -> fseparate LA extra ->
    P (AdvantageE G G' A')) ->
  ValidPackage (loc A) I A_export A -> P (Adv G G' A).
Proof.
move=> hp va.
pose pi := fresh (((G, loc G), (G', loc G')), extra) (loc A, A).
replace (Adv G G' A) with (AdvantageE G G' (pi ∙ A : nom_package)).
2: rewrite -{2}(@rename_alpha _ A pi) // AdvE /Pr' -link_sep_link //.
1: eapply hp; [exact: (rename_valid pi va) | symmetry; apply rename_alpha | | |].
all: rewrite ?fseparate_disj; eauto with nominal_db nocore.
all: try solve [rewrite /pi; eauto 12 with nominal_db nocore].
rewrite -link_sep_link //.
rewrite /pi.
eauto 12 with nominal_db nocore.
Qed.
