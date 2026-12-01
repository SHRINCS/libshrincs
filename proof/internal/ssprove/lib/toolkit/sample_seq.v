(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 *)

(** * Shrincs.internal.ssprove.lib.toolkit.sample_seq

    n-fold independent sampling as code, with the ValidCode instance
    package validity inference needs.  Used by every scheme's key
    generation (WOTS chain starts, FORS secrets, ...).

    Micro-test at the end of the file (see proof/STYLE.md). *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Export games.

Import PackageNotation.
#[local] Open Scope package_scope.


(* Micro-test: a package using sample_seq validates. *)
Module SampleSeqTest.

Definition TEST : nat := 990.

Definition test_pkg (d : dist 'nat) : game [interface [ TEST ] : { 'unit ~> 'list ('nat) } ] :=
  [package emptym ;
    [ TEST ] : { 'unit ~> 'list ('nat) } (_) {
      xs ← sample_seq d 5 ;;
      ret xs
    }
  ].

End SampleSeqTest.
