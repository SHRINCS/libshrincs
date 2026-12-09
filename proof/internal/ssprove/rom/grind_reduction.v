(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.grind_reduction

    The raw game forwards its four oracles to the option game, converting
    None to an abort. No EVAL access is needed by the reduction. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import grind.
Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Reduction.
Context (T : thf) (Mb : choice_type).

Definition R_grind : package (stcrp_option_rom.I_STCRP_option_rom T Mb)
    (stcrp_rom.I_STCRP_rom T Mb) :=
  [package emptym;
    [ stcrp.SQUERY ] : { th_T T × Mb ~> th_N T × 'nat } '(t, m) {
      found ← opr (stcrp_option.SQUERY,
        (th_T T × Mb, 'option (th_N T × 'nat))) (t, m) (fun x => ret x) ;;
      match found with Some yi => ret yi | None => fail end
    };
    [ stcrp.SGETPP ] : { 'unit ~> th_PP T } (_) {
      opr (stcrp_option.SGETPP, ('unit, th_PP T)) tt (fun x => ret x)
    };
    [ stcrp.SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } (x) {
      opr (stcrp_option.SCHECK, ('nat × (Mb × 'nat), 'bool)) x (fun y => ret y)
    };
    [ stcrp_rom.HASH ] : { stcrp_rom.hash_input T ~> th_N T } (x) {
      opr (stcrp_option_rom.HASH, (stcrp_option_rom.hash_input T, th_N T)) x
        (fun y => ret y)
    }
  ].

Lemma reduction_link_valid L {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (stcrp_rom.I_STCRP_rom T Mb) c) :
  ValidCode L (stcrp_option_rom.I_STCRP_option_rom T Mb) (code_link c R_grind).
Proof.
have vr : ValidPackage L (stcrp_option_rom.I_STCRP_option_rom T Mb)
    (stcrp_rom.I_STCRP_rom T Mb) R_grind.
{ apply: (valid_package_inject_locations _ _ _ _ _ _ (pack_valid R_grind)).
  exact: fsub0map. }
exact: valid_code_link _ _ _ _ _ _ vc vr.
Qed.

End Reduction.
