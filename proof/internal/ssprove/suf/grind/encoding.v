(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.encoding

    SCHECK distinguishes a new digest or a new two-byte counter.
    The equivalence holds for arbitrary natural counter arguments. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove Require Import shape.
From Shrincs.internal.ssprove.rom Require Import grind_encoding.
From mathcomp Require Import word_ssrZ word.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

#[local] Open Scope nat_scope.

Lemma wots_c_grind_enc_neq t m i m0 i0 :
  wots_c_grind_class t ->
  (wots_c_grind_enc t m i != wots_c_grind_enc t m0 i0) =
    ((m != m0) || (uint U16 i != uint U16 i0))%bool.
Proof.
move=> hc.
rewrite -negb_and; congr negb.
apply/idP/andP.
- move/eqP=> he.
  have [_ hm] := grinding_encoding_slice_inj t t m m0 i i0 hc hc he.
  subst m0.
  split; first by rewrite eqxx.
  have hb : grinding_message m (uint U16 i) = grinding_message m (uint U16 i0)
    := congr1 snd he.
  rewrite /grinding_message in hb.
  have hw := congr1 (int_from_bytes U16)
    (jasmin_util.cat_inj_head (jasmin_util.cat_inj_head hb)).
  by apply/eqP; rewrite !int_from_to_bytes_2 in hw.
- move=> [/eqP -> /eqP hw].
  by rewrite /wots_c_grind_enc hw eqxx.
Qed.

Lemma wots_c_grind_enc_wrap t m i :
  wots_c_grind_enc t m (i + wots_c_counter_max) = wots_c_grind_enc t m i.
Proof.
have hw : uint U16 (i + wots_c_counter_max) = uint U16 i.
{ apply: wunsigned_inj.
  rewrite /uint !wunsigned_repr /wots_c_counter_max Znat.Nat2Z.inj_add
    Z_of_nat_expn2.
  change ((Z.of_nat i + 65536) mod 65536 = Z.of_nat i mod 65536)%Z.
  by rewrite -{1}(Z.mul_1_l 65536) Z.mod_add. }
by rewrite /wots_c_grind_enc hw.
Qed.
