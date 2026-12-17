(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.sticky

    Neither a refused call nor a completed one can clear a collision
    or change a sampled seed. The seed log and the paid counter satisfy
    the same numerical invariant as in the option game. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_shadow grind_search smtcr_shadow smtcr_sticky
  completion completed_invariant.
From Shrincs.internal.ssprove.rom Require Import grind_sticky grind_numeric smtcr_numeric.
From Shrincs.internal.ssprove.suf.grind Require Import shadow.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow.
Import strong_shadow.
#[local] Open Scope package_scope.

Section Sticky.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)).

Lemma query_preserves (P : heap -> Prop) prp cap p real t m :
  completed_preserves P (if real then pp ← get_pp T ;; ret tt else ret tt) ->
  (forall x, completed_preserves P (read_row T real x)) ->
  (forall h v, P h -> P (set_heap h (tcr_tws_loc T) v)) ->
  (forall h v, P h -> P (set_heap h (stcrp_option.stcr_option_tgts_loc T Mb) v)) ->
  (forall h v, P h -> P (set_heap h (targets_loc T (row_input T)) v)) ->
  completed_preserves P (query_body T Mb C anchor enc prp cap p real t m).
Proof.
move=> hprepare hrow htws hrec htgt.
rewrite /query_body.
apply: completed_assert_preserves.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => tws.
apply: completed_assert_preserves.
apply: completed_assert_preserves.
apply: completed_put_preserves; first by move=> h hp; apply: htws hp.
apply: completed_preserves_bind hprepare _ => u.
apply: completed_preserves_bind.
- apply: search_preserves => i hc; exact: hrow.
- move=> [[y i]|]; last exact: completed_ret_preserves.
  apply: completed_get_preserves => tgts.
  apply: completed_put_preserves; first by move=> h hp; apply: hrec hp.
  apply: completed_get_preserves => targets.
  apply: completed_put_preserves; first by move=> h hp; apply: htgt hp.
  exact: completed_ret_preserves.
Qed.

Lemma check_preserves (P : heap -> Prop) q b j m ctr :
  completed_preserves P (rom_charge 4101 q) ->
  (forall x, completed_preserves P (read_hash T x)) ->
  (forall x y, completed_preserves P (mark T (row_input T) decode x y)) ->
  completed_preserves P (check_body T Mb decode C enc q b j m ctr).
Proof.
move=> hcharge hread hmark.
rewrite /check_body /getSome.
apply: completed_get_preserves => r.
apply: completed_assert_preserves.
apply: completed_get_preserves => ppo.
case: ppo => [pp|]; last first.
{ move=> h hp out; rewrite probability.assertD_false completed_bind_fail.
  by move=> /in_dunit ->. }
rewrite probability.assertD_true.
cbn [bind].
apply: completed_get_preserves => tgts.
case: (getm tgts j) => [[t [m0 i0]]|]; last exact: completed_ret_preserves.
case: (C (enc t m0 i0).1 && C (enc t m ctr).1 && (enc t m ctr != enc t m0 i0));
  last exact: completed_ret_preserves.
apply: completed_preserves_bind hcharge _ => u.
apply: completed_preserves_bind (hread _) _ => y.
apply: completed_preserves_bind (hmark _ y) _ => u'.
apply: completed_preserves_bind (hread _) _ => y0.
exact: completed_ret_preserves.
Qed.

Lemma protected_query_code s prp cap p real t m :
  completed_preserves (protected T s)
    (query_body T Mb C anchor enc prp cap p real t m).
Proof.
apply: query_preserves.
- case: real; last exact: completed_ret_preserves.
  apply: completed_preserves_bind (protected_seed_code T s) _ => pp.
  exact: completed_ret_preserves.
- exact: protected_row_code.
all: by move=> h v hp; apply: protected_put hp.
Qed.

Lemma protected_check_code s q b j m ctr :
  completed_preserves (protected T s) (check_body T Mb decode C enc q b j m ctr).
Proof.
apply: check_preserves.
- exact: protected_charge_code.
- exact: protected_read_code.
- exact: protected_mark_code.
Qed.

Lemma protected_oracle s prp cap p q real b o x :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (protected T s)
    (resolve (shadow_game T Mb decode C anchor enc prp cap p q real b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: protected_query_code.
- case: x; exact: protected_reveal_code.
- case: x => j [m ctr]; exact: protected_check_code.
- case: x => t m; exact: protected_eval_code.
- exact: protected_hash_code.
Qed.

Lemma shadow_oracle_bad prp cap p q real b o x :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (fun h => is_true (bad T h))
    (resolve (shadow_game T Mb decode C anchor enc prp cap p q real b) o x).
Proof.
move=> ho h hb out hout.
have [_ hm] := protected_oracle h prp cap p q real b o x ho h
  (protected_refl T h) out hout.
exact: hm hb.
Qed.

Lemma shadow_oracle_seed prp cap p q real b o x pp :
  fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (fun h => get_heap h (tcr_pp_loc T) = Some pp)
    (resolve (shadow_game T Mb decode C anchor enc prp cap p q real b) o x).
Proof.
move=> ho h hp out hout.
have [hm _] := protected_oracle h prp cap p q real b o x ho h
  (protected_refl T h) out hout.
exact: hm pp hp.
Qed.
End Sticky.

Section Numeric.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * row_input T)) (q : nat).

Lemma numeric_query prp cap p t m : completed_preserves (numeric T q)
    (query_body T Mb C anchor enc prp cap p false t m).
Proof.
apply: query_preserves; first exact: completed_ret_preserves.
- exact: numeric_row.
all: by move=> h v hn; apply: numeric_put hn.
Qed.

Lemma numeric_check b j m ctr : completed_preserves (numeric T q)
    (check_body T Mb decode C enc q b j m ctr).
Proof.
apply: check_preserves.
- exact: numeric_charge.
- exact: numeric_read.
- exact: grind_numeric.numeric_mark.
Qed.

Lemma numeric_oracle prp cap p b o x : fhas (stcrp_option_rom.I_STCRP_option_rom T Mb) o ->
  completed_preserves (numeric T q)
    (resolve (shadow_game T Mb decode C anchor enc prp cap p q false b) o x).
Proof.
move=> ho; fmap_invert ho; rewrite /shadow_game /resolve /= coerce_kleisliE.
- case: x => t m; exact: numeric_query.
- case: x; exact: numeric_reveal.
- case: x => j [m ctr]; exact: numeric_check.
- case: x => t m; exact: numeric_eval.
- exact: grind_numeric.numeric_hash.
Qed.

End Numeric.
