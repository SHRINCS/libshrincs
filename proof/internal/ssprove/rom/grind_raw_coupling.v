(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_raw_coupling

    Four exact oracle simulations relate the raw game to the option
    backend. Only target selection needs the p<=1 restriction. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  grind grind_transport grind_normalize grind_seed grind_reduction
  grind_raw_query grind_raw_check.
From mathcomp Require Import reals distr realsum.
Import PackageNotation smtcr.
#[local] Open Scope package_scope.

Local Opaque stcrp_option_rom.get_pp stcrp_rom.get_pp
  stcrp_option_rom.read_hash stcrp_rom.read_hash.

Section Coupling.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat).

Definition reduced_game b := link (R_grind T Mb)
  (stcrp_option_rom.STCRP_option_rom T C Mb anchor enc prp cap p q b).

Lemma raw_hash_transfer b x h :
  Pr_code (resolve (reduced_game b)
    (stcrp_rom.HASH, (stcrp_rom.hash_input T, th_N T)) x) (normalize T anchor h) =
  dmargin (tw_pair (normalize T anchor))
    (Pr_code (resolve (stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
      (stcrp_rom.HASH, (stcrp_rom.hash_input T, th_N T)) x) h).
Proof.
rewrite /reduced_game resolve_link /R_grind /resolve /= coerce_kleisliE.
cbn [code_link].
rewrite bind_ret /stcrp_option_rom.STCRP_option_rom /stcrp_rom.STCRP_rom /resolve /=
  !coerce_kleisliE.
apply: pr_transport_bind.
- exact: (normalize_frame T Mb anchor _ (frame_charge_valid T Mb q) h).
- move=> u s; exact: (normalize_frame T Mb anchor _ (frame_read_valid T Mb x) s).
Qed.

Lemma raw_reveal_transfer b h :
  Pr_code (resolve (reduced_game b) (stcrp.SGETPP, ('unit, th_PP T)) tt)
    (normalize T anchor h) =
  dmargin (tw_pair (normalize T anchor))
    (Pr_code (resolve (stcrp_rom.STCRP_rom T C Mb enc prp cap p q b)
      (stcrp.SGETPP, ('unit, th_PP T)) tt) h).
Proof.
rewrite /reduced_game resolve_link /R_grind /resolve /= coerce_kleisliE.
cbn [code_link].
rewrite bind_ret /stcrp_option_rom.STCRP_option_rom /stcrp_rom.STCRP_rom /resolve /=
  !coerce_kleisliE.
apply: pr_transport_bind.
- exact: (normalize_frame T Mb anchor _ (frame_seed_valid T Mb) h).
- move=> pp s.
  rewrite !Pr_code_put !Pr_code_ret dmarginE dlet_unit_ext /tw_pair /=.
  by rewrite normalize_put.
Qed.

Lemma raw_oracle_transfer (hp : (p <= 1)%nat) b o x h :
  fhas (stcrp_rom.I_STCRP_rom T Mb) o -> ready T h ->
  Pr_code (resolve (reduced_game b) o x) (normalize T anchor h) =
  dmargin (tw_pair (normalize T anchor))
    (Pr_code (resolve (stcrp_rom.STCRP_rom T C Mb enc prp cap p q b) o x) h).
Proof.
move=> ho hi; fmap_invert ho.
- case: x => t m.
  rewrite /reduced_game resolve_link /R_grind /resolve /= coerce_kleisliE.
  cbn [code_link].
  rewrite /stcrp_option_rom.STCRP_option_rom /stcrp_rom.STCRP_rom /resolve /=
    !coerce_kleisliE.
  have hk (G : raw_package) :
    (fun found : option (th_N T * nat) =>
      code_link (match found with Some yi => ret yi | None => fail end) G) =
    (fun found : option (th_N T * nat) =>
      match found with Some yi => ret yi | None => fail end).
  { apply: functional_extensionality => found; by case: found. }
  rewrite hk.
  exact: (raw_query_transfer T C Mb anchor enc prp cap p hp h t m).
- case: x; exact: raw_reveal_transfer.
- case: x => j [m ctr].
  rewrite /reduced_game resolve_link /R_grind /resolve /= coerce_kleisliE.
  cbn [code_link].
  rewrite bind_ret /stcrp_option_rom.STCRP_option_rom /stcrp_rom.STCRP_rom /resolve /=
    !coerce_kleisliE.
  exact: raw_check_transfer hi.
- exact: raw_hash_transfer.
Qed.

End Coupling.
