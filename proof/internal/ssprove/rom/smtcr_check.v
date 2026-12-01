(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smtcr_check

    A recorded target read is cached after the paid candidate evaluation.
    Isolate that paid step for collision accounting and good-event coupling. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle smtcr smtcr_shadow smtcr_state smtcr_invariant smtcr_post
  smtcr_semantics completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smtcr smtcr_rom smtcr_shadow.
#[local] Open Scope package_scope.

Lemma bind_record_ret {A B : choiceType} (c : raw_code A)
    (tag : A -> raw_code 'unit) (k : A -> raw_code B) :
  bind (x ← c ;; tag x ;; ret x) k = (x ← c ;; tag x ;; k x).
Proof.
rewrite bind_assoc.
congr (bind c _).
apply functional_extensionality => x.
by rewrite bind_assoc.
Qed.

Section Check.
Context (T : thf) (C : th_T T -> bool) (hN : LosslessCode (th_dN T)).

Lemma shadow_check_tail h pp t m0 y0 m b : state_inv T C h ->
  get_heap h tcr_rev_loc = true -> get_heap h (tcr_pp_loc T) = Some pp ->
  getm (get_heap h (targets_loc T)) t = Some (m0, y0) ->
  completed_run
    (y ← read_hash T ((pp, t), m) ;; mark T ((pp, t), m) y ;;
      y0' ← read_hash T ((pp, t), m0) ;;
      ret (if b then (m != m0) && (y == y0') else false)) h =
  \dlet_(out <- completed_run
      (y ← read_hash T ((pp, t), m) ;; mark T ((pp, t), m) y ;; ret y) h)
    dunit (match out.1 with
      | Some y => Some (if b then (m != m0) && (y == y0) else false)
      | None => None
      end, out.2).
Proof.
move=> hi hr hp ht.
rewrite -bind_record_ret completed_run_bind.
apply: distr_ext => z.
apply: eq_in_dlet => // -[[y|] s] ho z' /=; last by [].
have hi' := shadow_paid_read_inv T C hN h ((pp, t), m) (Some y, s) hi hr ho.
have hf l (hm : l.1 != (map_loc T).1) (hb : l.1 != hit_loc.1) :=
  shadow_paid_read_frame T hN h ((pp, t), m) (Some y, s) l hm hb ho.
have hr' : get_heap s tcr_rev_loc = true by rewrite hf.
have hp' : get_heap s (tcr_pp_loc T) = Some pp by rewrite hf.
have ht' : getm (get_heap s (targets_loc T)) t = Some (m0, y0) by rewrite hf.
have hc := target_coherent T C s hi' t m0 y0 ht'.
rewrite hr' in hc.
rewrite /read_hash /rom_read.
cbn [bind completed_run].
by rewrite (hc pp hp').
Qed.

End Check.
