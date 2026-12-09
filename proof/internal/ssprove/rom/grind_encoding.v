(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_encoding

    A grinding input determines its anchor and base message independently
    of the counter. This separates target slices even when counters wrap.
    No injectivity in the counter, or predicate-density premise, is needed. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games schemes spec.
From Shrincs.internal.ssprove Require Import shape.

Import PackageNotation.
#[local] Open Scope package_scope.

Definition grinding_digest (t : tweak) (m : seq UInt8) : Bytes 32 :=
  [tuple of int_to_bytes t.1.1.2 4 ++ int_to_bytes t.1.2 4 ++
    int_to_bytes t.2 4 ++ slice m 0 20].

Definition grinding_decode (x : tweak * seq UInt8) : option (tweak * bytes 32) :=
  if wots_c_grind_class x.1 then
    Some (grinding_anchor x.1, grinding_digest x.1 x.2)
  else None.

Lemma grinding_anchor_idempotent t :
  grinding_anchor (grinding_anchor t) = grinding_anchor t.
Proof. by case: t => [[[[[height index] ty] w1] w2] w3]. Qed.

Lemma grinding_encoded_anchor t m :
  grinding_anchor (grinding_tweak t m) = grinding_anchor t.
Proof. by case: t => [[[[[height index] ty] w1] w2] w3]. Qed.

Lemma grinding_encoded_class t m :
  wots_c_grind_class (grinding_tweak t m) = wots_c_grind_class t.
Proof. by case: t => [[[[[height index] ty] w1] w2] w3]. Qed.

Lemma grinding_digest_decode t (m : bytes 32) ctr :
  grinding_digest (grinding_tweak t m) (grinding_message m ctr) = m.
Proof.
case: t => [[[[[height index] ty] w1] w2] w3].
rewrite /grinding_digest /grinding_tweak /grinding_message.
rewrite !int_to_from_bytes_4 slice_cat_head.
apply: val_inj.
change (slice m 0 4 ++ slice m 4 4 ++ slice m 8 4 ++ slice m 12 20 = tval m).
by rewrite -!slice_cat slice_all.
Qed.

Lemma grinding_decode_encoding t m i :
  wots_c_grind_class t ->
  grinding_decode (wots_c_grind_enc t m i) = Some (grinding_anchor t, m).
Proof.
move=> hc.
rewrite /grinding_decode /wots_c_grind_enc grinding_encoded_class hc.
by rewrite grinding_encoded_anchor grinding_digest_decode.
Qed.

Lemma grinding_decode_outside x :
  ~~ wots_c_grind_class x.1 -> grinding_decode x = None.
Proof. by move=> hc; rewrite /grinding_decode (negbTE hc). Qed.

Lemma grinding_encoding_slice_inj t t' m m' i i' :
  wots_c_grind_class t -> wots_c_grind_class t' ->
  wots_c_grind_enc t m i = wots_c_grind_enc t' m' i' ->
  grinding_anchor t = grinding_anchor t' /\ m = m'.
Proof.
move=> hc hc' /(congr1 grinding_decode).
rewrite !grinding_decode_encoding //.
by move=> [-> ->].
Qed.
