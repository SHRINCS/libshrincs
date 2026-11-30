(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.smpre_security

    The public SM-PRE game stores hidden messages in the concrete game's
    order. Perfect memoization equivalence transfers the image-caching
    proof's q/M + q/N bound without changing the public statement. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import smpre smpre_memo smpre_cached_security.
From mathcomp Require Import reals distr realsum.

Import PackageNotation smpre_rom GRing.Theory.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.
#[local] Open Scope ring_scope.

Section Security.
Context (T : thf).
Context (hM : LosslessCode (th_dM T)) (hN : LosslessCode (th_dN T))
  (hPP : LosslessCode (th_dPP T)).
Context (M N : nat) (hMpos : (0 < M)%nat) (hNpos : (0 < N)%nat)
  (encM : 'I_M -> th_M T) (hencM : injective encM)
  (uniformM : Pr_fst (th_dM T) = dmargin encM (uniform M).π2)
  (encN : 'I_N -> th_N T) (hencN : injective encN)
  (uniformN : Pr_fst (th_dN T) = dmargin encN (uniform N).π2).

Theorem smpre_rom_bound C p q (A : nom_package) :
  ValidPackage (loc A) (I_SMPRE_rom T) A_export A ->
  AdvOf (SMPRE_rom T C p q) A <= q%:R / M%:R + q%:R / N%:R.
Proof.
move=> hA.
rewrite (AdvOf_perfect (fun b => smpre_memo_perfect T C p q b)).
exact: (smpre_cached_bound T hM hN hPP M N hMpos hNpos
  encM hencM uniformM encN hencN uniformN C p q A hA).
Qed.

End Security.
