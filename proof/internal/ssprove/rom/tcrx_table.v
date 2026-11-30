(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_table

    Reindex the lazy random-function table by the injective orbit encoding.
    Lookups and updates commute with this change of coordinates. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import smtcr tcrx_orbit.

Section Table.
Context (T : thf) (partner : th_T T -> th_T T).

Definition encode_table (tab : {fmap smtcr_rom.hash_input T -> th_N T}) :=
  mapm2 (encode_input T partner) id tab.

Definition decode_input (x : smtcr_rom.hash_input (orbit_thf T)) :
    smtcr_rom.hash_input T := ((x.1.1, x.2.1), x.2.2).

Lemma decode_encode : cancel (encode_input T partner) decode_input.
Proof. by case=> [[pp t] m]. Qed.

Lemma encode_table_get tab x :
  getm (encode_table tab) (encode_input T partner x) = getm tab x.
Proof.
rewrite /encode_table mapm2E; first exact: encode_input_injective.
by case: (getm tab x).
Qed.

Lemma encode_table_lookup tab x : getm (encode_table tab) x =
  if encode_input T partner (decode_input x) == x then
    getm tab (decode_input x) else None.
Proof.
case: (eqVneq (encode_input T partner (decode_input x)) x) => he.
- by rewrite -{1}he encode_table_get.
- apply/dommPn.
  rewrite /encode_table domm_map2.
  apply/negP => /imfsetP [y _ hy].
  by move: he; rewrite hy decode_encode eqxx.
Qed.

Lemma encode_table_set tab x y :
  encode_table (setm tab x y) =
  setm (encode_table tab) (encode_input T partner x) y.
Proof.
apply/eq_fmap => z.
rewrite encode_table_lookup !setmE encode_table_lookup.
case: (eqVneq (encode_input T partner (decode_input z)) z) => hz.
- have he := inj_eq (encode_input_injective T partner) (decode_input z) x.
  rewrite hz in he.
  by rewrite he.
- have hn : z != encode_input T partner x.
  { apply/negP => /eqP he.
    by move: hz; rewrite he decode_encode eqxx. }
  by rewrite (negbTE hn).
Qed.

Lemma encode_table_empty : encode_table emptym = emptym.
Proof. by []. Qed.

Lemma encode_targets_set (tab : {fmap nat -> th_T T * th_M T}) j tm :
  mapm (encode_target T partner) (setm tab j tm) =
  setm (mapm (encode_target T partner) tab) j (encode_target T partner tm).
Proof.
apply/eq_fmap => k.
rewrite !mapmE !setmE.
by case: (k == j) => //; rewrite mapmE.
Qed.

End Table.
