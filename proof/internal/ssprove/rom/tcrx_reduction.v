(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_reduction

    The partner-orbit reduction to SM-TCR. Its private metadata records the
    original targets for the stricter TCRX eligibility test. The backend
    reserves canonical orbits and hashes injectively encoded inputs. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import smtcr tcrx tcrx_orbit.

Import PackageNotation.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Reduction.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p : nat).

Definition reduction_locations := [fmap tcrx.tcrx_tgts_loc T;
  tcrx.tcrx_tws_loc T; tcrx.tcrx_rev_loc].

Definition R_tcrx : package (smtcr_rom.I_SMTCR_rom (orbit_thf T))
    (tcrx_rom.I_TCRX_rom T) :=
  [package reduction_locations;
    [ tcrx.XQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert (C t) ;;
      revealed ← get tcrx.tcrx_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get (tcrx.tcrx_tws_loc T) ;;
      #assert (size tws < p)%nat ;;
      #assert (t \notin tws) ;;
      #assert (partner t \notin tws) ;;
      tgts ← get (tcrx.tcrx_tgts_loc T) ;;
      #put (tcrx.tcrx_tgts_loc T) := setm tgts (size tws) (t, m) ;;
      #put (tcrx.tcrx_tws_loc T) := rcons tws t ;;
      opr (smtcr.TQUERY, (th_T T × (th_T T × th_M T), th_N T))
        (orbit T partner t, (t, m)) (fun y => ret y)
    };
    [ tcrx.XGETPP ] : { 'unit ~> th_PP T } (_) {
      pp ← opr (smtcr.GETPP, ('unit, th_PP T)) tt (fun pp => ret pp) ;;
      #put tcrx.tcrx_rev_loc := true ;;
      ret pp
    };
    [ tcrx.XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool } '(j, (t, m)) {
      revealed ← get tcrx.tcrx_rev_loc ;;
      #assert revealed ;;
      _ ← opr (smtcr.GETPP, ('unit, th_PP T)) tt (fun pp => ret pp) ;;
      tgts ← get (tcrx.tcrx_tgts_loc T) ;;
      match getm tgts j with
      | None => ret false
      | Some (t0, m0) =>
          if C t && ((t == t0) || (t == partner t0)) && (m != m0) then
            opr (smtcr.CHECK, ('nat × (th_T T × th_M T), 'bool))
              (j, (t, m)) (fun b => ret b)
          else ret false
      end
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      opr (EVAL, (th_T T × (th_T T × th_M T), th_N T))
        (orbit T partner t, (t, m)) (fun y => ret y)
    };
    [ tcrx_rom.HASH ] : { tcrx_rom.hash_input T ~> th_N T } (x) {
      opr (smtcr_rom.HASH, (smtcr_rom.hash_input (orbit_thf T), th_N T))
        (encode_input T partner x) (fun y => ret y)
    }
  ].

End Reduction.
