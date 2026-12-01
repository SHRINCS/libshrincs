(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_orbit

    Encode each partner orbit as one SM-TCR tweak. The original tweak
    remains in the message, so distinct random-function inputs stay distinct.
    Only involution and preservation of the static class are required. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import smtcr.

Import PackageNotation.
#[local] Open Scope package_scope.

Section Orbit.
Context (T : thf) (partner : th_T T -> th_T T).

Definition orbit (t : th_T T) : th_T T :=
  if (t <= partner t)%ord then t else partner t.

Definition orbit_thf : thf := {|
  th_PP := th_PP T;
  th_T := th_T T;
  th_M := th_T T × th_M T;
  th_N := th_N T;
  th_eval := fun pp _ tm => th_eval T pp tm.1 tm.2;
  th_dPP := th_dPP T;
  th_dM := {code fail};
  th_dN := th_dN T
|}.

Definition encode_target (tm : th_T T * th_M T) :=
  (orbit tm.1, tm).

Definition encode_input (x : smtcr_rom.hash_input T) :
    smtcr_rom.hash_input orbit_thf :=
  ((x.1.1, orbit x.1.2), (x.1.2, x.2)).

Lemma encode_input_injective : injective encode_input.
Proof. by move=> [[pp t] m] [[pp' t'] m'] /= [-> _ [-> ->]]. Qed.

Context (partnerK : involutive partner).

Lemma orbit_partner t : orbit (partner t) = orbit t.
Proof.
rewrite /orbit partnerK.
rewrite !Ord.leq_eqVlt [partner t == t]eq_sym.
by case: (Ord.ltgtP t (partner t)) => // ->.
Qed.

Lemma orbit_choice t : orbit t = t \/ orbit t = partner t.
Proof. rewrite /orbit; case: (_ <= _)%ord; by [left | right]. Qed.

Lemma orbit_eq t u : (orbit t == orbit u) = ((t == u) || (t == partner u))%bool.
Proof.
apply/idP/idP.
- move/eqP=> he.
  have [ht|ht] := orbit_choice t; have [hu|hu] := orbit_choice u.
  + by rewrite ht hu in he; rewrite he eqxx.
  + by rewrite ht hu in he; rewrite he eqxx orbT.
  + have et : t = partner u by rewrite -(partnerK t) -ht he hu.
    by rewrite et eqxx orbT.
  + have et : t = u by rewrite -(partnerK t) -ht he hu partnerK.
    by rewrite et eqxx.
- case/orP=> /eqP ->; first exact: eqxx.
  by rewrite orbit_partner eqxx.
Qed.

Lemma orbit_mem t ts :
  (orbit t \in map orbit ts) = ((t \in ts) || (partner t \in ts))%bool.
Proof.
elim: ts => [|u ts ih] //=.
rewrite !in_cons orbit_eq ih.
have ep : (t == partner u) = (partner t == u).
{ by rewrite -(inj_eq (can_inj partnerK)) partnerK. }
by rewrite ep; case: (t == u); case: (partner t == u);
  case: (t \in ts); case: (partner t \in ts).
Qed.

Lemma orbit_class (C : th_T T -> bool)
    (partnerC : forall t, C (partner t) = C t) t : C (orbit t) = C t.
Proof. rewrite /orbit; case: (_ <= _)%ord => //; exact: partnerC. Qed.

End Orbit.
