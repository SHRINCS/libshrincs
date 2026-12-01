(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_parser

    Pure parsing of a full stateless message digest. Public context tags
    remain in every entry, exactly as in the concrete ITSR game. The pin
    below separates parsing from the concrete H_msg_sl evaluation. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import spec games schemes.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Import BinInt.

Lemma shrincs_itsr_digest_pin R m :
  slh_dsa_digest_message R m.1 m.2.1 m.2.2 =
  shrincs_itsr_digest (kh_eval shrincs_itsr_khf R m).
Proof. by []. Qed.

Lemma shrincs_itsr_parse_pin R m :
  shrincs_itsr_g R m =
  shrincs_itsr_parse m (kh_eval shrincs_itsr_khf R m).
Proof. by []. Qed.
