(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_check

    A selected target stays cached after the paid candidate read. The
    check therefore has only one probabilistic collision opportunity. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind_shadow grind_state grind_post grind_semantics
  smtcr_shadow smtcr_state smtcr_invariant smtcr_check
  completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow grind_shadow grind_state grind_post grind_semantics.
#[local] Open Scope package_scope.

Section Check.
Context (T : thf) (Mb : choice_type)
  (C : th_T T -> bool) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (decode : row_input T -> option (th_T T * Mb)).
Context (hN : LosslessCode (th_dN T)).

Lemma shadow_check_tail h pp j t m0 i0 y0 x b : state_inv T Mb C anchor enc decode h ->
  get_heap h tcr_rev_loc = true -> get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0)) ->
  getm (get_heap h (targets_loc T Mb)) (anchor t) = Some (m0, y0) ->
  completed_run
    (y ← read_hash T x ;; mark T Mb decode x y ;;
      y0' ← read_hash T ((pp, (enc t m0 i0).1), (enc t m0 i0).2) ;;
      ret (if b then y == y0' else false)) h =
  \dlet_(out <- completed_run
      (y ← read_hash T x ;; mark T Mb decode x y ;; ret y) h)
    dunit (match out.1 with
      | Some y => Some (if b then y == y0 else false)
      | None => None
      end, out.2).
Proof.
move=> hi hr hp ht hy.
rewrite -bind_record_ret completed_run_bind.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[y|] s] ho z' /=; last by [].
have hi' := shadow_paid_read_inv T Mb decode hN C anchor enc h x (Some y, s) hi hr ho.
have hf l (hm : l.1 != (map_loc T).1) (hb : l.1 != hit_loc.1) :=
  shadow_paid_read_frame T Mb decode hN h x (Some y, s) l hm hb ho.
have hr' : get_heap s tcr_rev_loc = true by rewrite hf.
have hp' : get_heap s (tcr_pp_loc T) = Some pp by rewrite hf.
have ht' : getm (get_heap s (stcrp_option.stcr_option_tgts_loc T Mb)) j = Some (t, (m0, i0))
  by rewrite hf.
have hy' : getm (get_heap s (targets_loc T Mb)) (anchor t) = Some (m0, y0)
  by rewrite hf.
have hc := target_coherent T Mb C anchor enc decode s hi' j t m0 i0 y0 ht' hy'.
rewrite hr' in hc.
rewrite /read_hash /rom_read.
cbn [bind completed_run].
by rewrite (hc pp hp').
Qed.

End Check.
