(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 *)

(** * Shrincs.games: security experiments

    The search experiments compare their success test with an always-false test. Their public seed is sampled lazily once and shared by every oracle of the experiment. Target selection closes when the seed is revealed. The PRF experiment keeps its key hidden. The KOTS experiment commits the message before generating a key and aborts if signing fails. *)

From mathcomp Require Export boot order algebra.
From HB Require Import structures.
From mathcomp Require Import word reals distr.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Stdlib Require Export Utf8.
From extructures Require Export ord fset fmap.
From Equations Require Export Equations.
Require Equations.Prop.DepElim.
Set Equations With UIP.

Set Bullet Behavior "Strict Subproofs".
Set Default Goal Selector "!".
Set Primitive Projections.

From SSProve.Crypt Require Export NominalPrelude TotalProbability HybridArgument.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(* Signing may refuse or return a signature and an updated secret key. SParam is chosen by the adversary before key generation. *)
Record sig_scheme := {
  Pk : choice_type ;
  Sk : choice_type ;
  Msg : choice_type ;
  Sig : choice_type ;
  SParam : choice_type ;
  keygen : SParam -> dist (Sk × Pk) ;
  sign : Sk -> Msg -> dist ('option (Sig × Sk)) ;
  verify : Pk -> Msg -> Sig -> bool
}.

(* The hash and its samplers are data. Each experiment below states the access it gives to them. *)
Record thf := {
  th_PP : choice_type ;
  th_T  : choice_type ;
  th_M  : choice_type ;
  th_N  : choice_type ;
  th_eval : th_PP -> th_T -> th_M -> th_N ;
  th_dPP : dist th_PP ;
  th_dM  : dist th_M ;
  th_dN  : dist th_N
}.

Record khf := {
  kh_K : choice_type ;
  kh_M : choice_type ;
  kh_N : choice_type ;
  kh_eval : kh_K -> kh_M -> kh_N ;
  kh_dK : dist kh_K ;
  kh_dN : dist kh_N
}.

(* Evaluation is available outside the static target class, under the same lazily sampled public seed. *)
Definition EVAL : nat := 43.

(* T is the challenged hash. Target selection is restricted by target_class and budget p. For collision and preimage games, b selects the real success test or an always-false test. *)
Module smtcr.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section SMTCRGame.
Context (T : thf) (target_class : th_T T -> bool) (p : nat).

Definition TQUERY : nat := 40.
Definition GETPP : nat := 41.
Definition CHECK : nat := 42.

Definition tcr_pp_loc := mkloc 44 (None : option (th_PP T)).
Definition tcr_tgts_loc :=
  mkloc 45 (emptym : {fmap nat → (th_T T × th_M T)}).
Definition tcr_tws_loc := mkloc 46 ([::] : seq (th_T T)).
Definition tcr_rev_loc := mkloc 47 (false : bool).

Definition I_SMTCR :=
  [interface
    [ TQUERY ] : { th_T T × th_M T ~> th_N T } ;
    [ GETPP ] : { 'unit ~> th_PP T } ;
    [ CHECK ] : { 'nat × th_M T ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Choose at most p target messages at distinct tweaks before the seed is revealed. CHECK wins by supplying a different message with the same hash at one recorded tweak. *)
Definition SMTCR_game (b : bool) : game I_SMTCR :=
  [package [fmap tcr_pp_loc ; tcr_tgts_loc ; tcr_tws_loc ; tcr_rev_loc ] ;
    [ TQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get tcr_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get tcr_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      tgts ← get tcr_tgts_loc ;;
      #put tcr_tgts_loc := setm tgts (size tws) (t, m) ;;
      #put tcr_tws_loc := rcons tws t ;;
      ppo ← get tcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    } ;
    [ GETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get tcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put tcr_rev_loc := true ;;
      ret pp
    } ;
    [ CHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
      revealed ← get tcr_rev_loc ;;
      #assert revealed ;;
      if b then
        tgts ← get tcr_tgts_loc ;;
        match getm tgts j with
        | Some (t0, m0) =>
            ppo ← get tcr_pp_loc ;;
            pp ← match ppo with
                 | Some pp => ret pp
                 | None =>
                     pp ← th_dPP T ;;
                     #put tcr_pp_loc := Some pp ;;
                     ret pp
                 end ;;
            ret ((m != m0) && (th_eval T pp t0 m == th_eval T pp t0 m0))
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get tcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End SMTCRGame.
End smtcr.

Module smpre.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section SMPREGame.
Context (T : thf) (target_class : th_T T -> bool) (p : nat).

Definition PQUERY : nat := 50.
Definition PGETPP : nat := 51.
Definition PCHECK : nat := 52.

Definition pre_pp_loc := mkloc 54 (None : option (th_PP T)).
Definition pre_tgts_loc :=
  mkloc 55 (emptym : {fmap nat → (th_T T × th_M T)}).
Definition pre_tws_loc := mkloc 56 ([::] : seq (th_T T)).
Definition pre_rev_loc := mkloc 57 (false : bool).

Definition I_SMPRE :=
  [interface
    [ PQUERY ] : { th_T T ~> th_N T } ;
    [ PGETPP ] : { 'unit ~> th_PP T } ;
    [ PCHECK ] : { 'nat × th_M T ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* At each chosen tweak, return the hash of a fresh hidden message. After seed revelation, CHECK accepts any preimage of a recorded output, including the original hidden message. *)
Definition SMPRE_game (b : bool) : game I_SMPRE :=
  [package [fmap pre_pp_loc ; pre_tgts_loc ; pre_tws_loc ; pre_rev_loc ] ;
    [ PQUERY ] : { th_T T ~> th_N T } (t) {
      #assert (target_class t) ;;
      revealed ← get pre_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get pre_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      x ← th_dM T ;;
      tgts ← get pre_tgts_loc ;;
      #put pre_tgts_loc := setm tgts (size tws) (t, x) ;;
      #put pre_tws_loc := rcons tws t ;;
      ppo ← get pre_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put pre_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t x)
    } ;
    [ PGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get pre_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put pre_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put pre_rev_loc := true ;;
      ret pp
    } ;
    [ PCHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
      revealed ← get pre_rev_loc ;;
      #assert revealed ;;
      if b then
        tgts ← get pre_tgts_loc ;;
        match getm tgts j with
        | Some (t0, x0) =>
            ppo ← get pre_pp_loc ;;
            pp ← match ppo with
                 | Some pp => ret pp
                 | None =>
                     pp ← th_dPP T ;;
                     #put pre_pp_loc := Some pp ;;
                     ret pp
                 end ;;
            ret (th_eval T pp t0 m == th_eval T pp t0 x0)%B
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get pre_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put pre_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End SMPREGame.
End smpre.

Module smud.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section SMUDGame.
Context (T : thf) (target_class : th_T T -> bool) (p : nat).

Definition UQUERY : nat := 60.
Definition UGETPP : nat := 61.

Definition ud_pp_loc := mkloc 64 (None : option (th_PP T)).
Definition ud_tws_loc := mkloc 65 ([::] : seq (th_T T)).
Definition ud_rev_loc := mkloc 66 (false : bool).

Definition I_SMUD :=
  [interface
    [ UQUERY ] : { th_T T ~> th_N T } ;
    [ UGETPP ] : { 'unit ~> th_PP T } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Before seed revelation, answer distinct-tweak target queries with hashes of hidden random messages when b is true, or independent random outputs otherwise. Evaluation queries use the shared seed outside the target class. *)
Definition SMUD_game (b : bool) : game I_SMUD :=
  [package [fmap ud_pp_loc ; ud_tws_loc ; ud_rev_loc ] ;
    [ UQUERY ] : { th_T T ~> th_N T } (t) {
      #assert (target_class t) ;;
      revealed ← get ud_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get ud_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      (* Both game bits enforce the same query budget and distinctness. *)
      #put ud_tws_loc := rcons tws t ;;
      if b then
        ppo ← get ud_pp_loc ;;
        pp ← match ppo with
             | Some pp => ret pp
             | None =>
                 pp ← th_dPP T ;;
                 #put ud_pp_loc := Some pp ;;
                 ret pp
             end ;;
        x ← th_dM T ;;
        ret (th_eval T pp t x)
      else
        y ← th_dN T ;;
        ret y
    } ;
    [ UGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get ud_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put ud_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put ud_rev_loc := true ;;
      ret pp
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get ud_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put ud_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End SMUDGame.
End smud.

Module stcrp.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section STCRPGame.
Context (T : thf) (target_class : th_T T -> bool).
Context (Mb : choice_type) (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
        (prp : th_N T -> bool) (cap : nat) (p : nat).

Definition SQUERY : nat := 70.
Definition SGETPP : nat := 71.
Definition SCHECK : nat := 72.

Definition stcr_pp_loc := mkloc 74 (None : option (th_PP T)).
Definition stcr_tgts_loc :=
  mkloc 75 (emptym : {fmap nat → (th_T T × (Mb × 'nat))}).
Definition stcr_tws_loc := mkloc 76 ([::] : seq (th_T T)).
Definition stcr_rev_loc := mkloc 77 (false : bool).

Definition I_STCRP :=
  [interface
    [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat } ;
    [ SGETPP ] : { 'unit ~> th_PP T } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool }
  ].

(* A target query searches counters below cap and returns the first encoded hash satisfying the target class and prp, aborting on exhaustion. After seed revelation, CHECK requires a collision from a different base message. Both encoded tweaks must lie in the target class. The candidate counter need not be bounded or first acceptable. There is no evaluation oracle. *)
Definition STCRP_game (b : bool) : game I_STCRP :=
  [package [fmap stcr_pp_loc ; stcr_tgts_loc ; stcr_tws_loc ; stcr_rev_loc ] ;
    [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get stcr_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get stcr_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      ppo ← get stcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      let found := [seq i <- iota 0 cap |
        let q := enc t m i in
        if target_class q.1 then prp (th_eval T pp q.1 q.2) else false] in
      match found with
      | i :: _ =>
          tgts ← get stcr_tgts_loc ;;
          #put stcr_tgts_loc := setm tgts (size tws) (t, (m, i)) ;;
          #put stcr_tws_loc := rcons tws t ;;
          ret (th_eval T pp (enc t m i).1 (enc t m i).2, i)
      | [::] =>
          (* Counter search is bounded, so exhaustion aborts this query. *)
          #assert false ;;
          ret (th_eval T pp (enc t m 0).1 (enc t m 0).2, 0)
      end
    } ;
    [ SGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get stcr_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put stcr_rev_loc := true ;;
      ret pp
    } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
      revealed ← get stcr_rev_loc ;;
      #assert revealed ;;
      if b then
        tgts ← get stcr_tgts_loc ;;
        match getm tgts j with
        | Some (t0, (m0, i0)) =>
            ppo ← get stcr_pp_loc ;;
            pp ← match ppo with
                 | Some pp => ret pp
                 | None =>
                     pp ← th_dPP T ;;
                     #put stcr_pp_loc := Some pp ;;
                     ret pp
                 end ;;
            let target := enc t0 m0 i0 in
            let candidate := enc t0 m ctr in
            ret (if target_class target.1 && target_class candidate.1 then
                   (m != m0) &&
                   (th_eval T pp target.1 target.2 == th_eval T pp candidate.1 candidate.2)
                 else false)
        | None => ret false
        end
      else
        ret false
    }
  ].

End STCRPGame.
End stcrp.

Module prf.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section PRFGame.
Context (K : khf) (q : nat).

Definition FQUERY : nat := 80.

Definition prf_k_loc := mkloc 84 (None : option (kh_K K)).
Definition prf_qs_loc := mkloc 85 ([::] : seq (kh_M K)).

Definition I_PRF :=
  [interface
    [ FQUERY ] : { kh_M K ~> kh_N K }
  ].

(* Answer at most q distinct inputs using one hidden key when b is true, or independent random outputs otherwise. Unlike the tweakable-hash games, this game never reveals the key. *)
Definition PRF_game (b : bool) : game I_PRF :=
  [package [fmap prf_k_loc ; prf_qs_loc ] ;
    [ FQUERY ] : { kh_M K ~> kh_N K } (m) {
      ms ← get prf_qs_loc ;;
      #assert (size ms < q)%N ;;
      #assert (m \notin ms) ;;
      (* Distinct queries let the ideal branch sample without memoization. *)
      #put prf_qs_loc := rcons ms m ;;
      if b then
        ko ← get prf_k_loc ;;
        k ← match ko with
            | Some k => ret k
            | None =>
                k ← kh_dK K ;;
                #put prf_k_loc := Some k ;;
                ret k
            end ;;
        ret (kh_eval K k m)
      else
        y ← kh_dN K ;;
        ret y
    }
  ].

End PRFGame.
End prf.

Module kots.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section KOTSGame.
Context (S : sig_scheme).

Definition COMMIT : nat := 110.
Definition KFORGE : nat := 111.

Definition kots_pk_loc := mkloc 115 (None : option (Pk S)).
Definition kots_log_loc := mkloc 116 ([::] : seq (Msg S)).

Definition I_KOTS :=
  [interface
    [ COMMIT ] : { SParam S × Msg S ~> Pk S × 'option (Sig S) } ;
    [ KFORGE ] : { Msg S × Sig S ~> 'bool }
  ].

(* The adversary commits a message before key generation and receives its signature and public key only if signing succeeds. KFORGE accepts a valid signature on a different message when b is true, and always rejects otherwise. A failed commit aborts the experiment. *)
Definition KOTS_vc_game (b : bool) : game I_KOTS.
Proof.
  notypeclasses refine [package [fmap kots_pk_loc ; kots_log_loc ] ;
    [ COMMIT ] : { SParam S × Msg S ~> Pk S × 'option (Sig S) } '(sp, m) {
      pko ← get kots_pk_loc ;;
      #assert ~~ (isSome pko) ;;
      '(sk, pk) ← keygen S sp ;;
      r ← sign S sk m ;;
      match r with
      | Some (s, _) =>
          #put kots_pk_loc := Some pk ;;
          #put kots_log_loc := [:: m] ;;
          ret (pk, Some s)
      | None => @fail (Pk S × 'option (Sig S))
      end
    } ;
    [ KFORGE ] : { Msg S × Sig S ~> 'bool } '(m, s) {
      pk ← getSome kots_pk_loc ;;
      log ← get kots_log_loc ;;
      if b then
        ret (verify S pk m s && (m \notin log))
      else
        ret false
    }
  ].
  ssprove_valid.
  exact: valid_fail.
Defined.

End KOTSGame.
End kots.

Export smtcr smpre smud stcrp prf kots.

Definition tcr_budget (chain_count w : nat) : nat :=
  chain_count + chain_count * w.

Module stcrp_option.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section STCRPOptionGame.
Context (T : thf) (target_class : th_T T -> bool).
Context (Mb : choice_type) (anchor : th_T T -> th_T T)
        (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
        (prp : th_N T -> bool) (cap : nat) (p : nat).

Definition SQUERY : nat := 1000.
Definition SGETPP : nat := 1001.
Definition SCHECK : nat := 1002.

Definition stcr_option_pp_loc := mkloc 1000 (None : option (th_PP T)).
Definition stcr_option_tgts_loc :=
  mkloc 1001 (emptym : {fmap nat → (th_T T × (Mb × 'nat))}).
Definition stcr_option_tws_loc := mkloc 1002 ([::] : seq (th_T T)).
Definition stcr_option_rev_loc := mkloc 1003 (false : bool).

Definition I_STCRP_option :=
  [interface
    [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } ;
    [ SGETPP ] : { 'unit ~> th_PP T } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Every admitted query reserves the anchor of its base tweak, the part kept by
   the encoding. It consumes a slot even on search exhaustion, which returns None.
   Only successful slots are recorded.
   SCHECK requires revelation on both bits. Candidate counters are unrestricted.
   EVAL is available only outside the whole static target class. *)
Definition STCRP_option_game (b : bool) : game I_STCRP_option :=
  [package [fmap stcr_option_pp_loc ; stcr_option_tgts_loc ; stcr_option_tws_loc ; stcr_option_rev_loc ] ;
    [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get stcr_option_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get stcr_option_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (anchor t \notin tws) ;;
      #put stcr_option_tws_loc := rcons tws (anchor t) ;;
      ppo ← get stcr_option_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_option_pp_loc := Some pp ;;
               ret pp
           end ;;
      let found := [seq i <- iota 0 cap |
        let q := enc t m i in
        if target_class q.1 then prp (th_eval T pp q.1 q.2) else false] in
      match found with
      | i :: _ =>
          tgts ← get stcr_option_tgts_loc ;;
          #put stcr_option_tgts_loc := setm tgts (size tws) (t, (m, i)) ;;
          ret (Some (th_eval T pp (enc t m i).1 (enc t m i).2, i))
      | [::] =>
          ret None
      end
    } ;
    [ SGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get stcr_option_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_option_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put stcr_option_rev_loc := true ;;
      ret pp
    } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
      revealed ← get stcr_option_rev_loc ;;
      #assert revealed ;;
      pp ← getSome stcr_option_pp_loc ;;
      if b then
        tgts ← get stcr_option_tgts_loc ;;
        match getm tgts j with
        | Some (t0, (m0, i0)) =>
            let target := enc t0 m0 i0 in
            let candidate := enc t0 m ctr in
            ret (if target_class target.1 && target_class candidate.1 then
                   (m != m0) &&
                   (th_eval T pp target.1 target.2 == th_eval T pp candidate.1 candidate.2)
                 else false)
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get stcr_option_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put stcr_option_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End STCRPOptionGame.
End stcrp_option.

(** Strong option grinding compares encoded inputs. A second counter on
    the same digest can win if its encoding differs and the hashes agree.
    Two counters with the same encoding cannot witness a collision. *)
Module stcrp_option_strong.

Import stcrp_option.

Section Game.
Context (T : thf) (target_class : th_T T -> bool).
Context (Mb : choice_type) (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p : nat).

Definition STCRP_option_strong_game (b : bool) :
    game (I_STCRP_option T Mb) :=
  [package [fmap (stcr_option_pp_loc T) ; (stcr_option_tgts_loc T Mb) ;
    (stcr_option_tws_loc T) ; stcr_option_rev_loc ] ;
    [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get stcr_option_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get (stcr_option_tws_loc T) ;;
      #assert (size tws < p)%N ;;
      #assert (anchor t \notin tws) ;;
      #put (stcr_option_tws_loc T) := rcons tws (anchor t) ;;
      ppo ← get (stcr_option_pp_loc T) ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put (stcr_option_pp_loc T) := Some pp ;;
               ret pp
           end ;;
      let found := [seq i <- iota 0 cap |
        let q := enc t m i in
        if target_class q.1 then prp (th_eval T pp q.1 q.2) else false] in
      match found with
      | i :: _ =>
          tgts ← get (stcr_option_tgts_loc T Mb) ;;
          #put (stcr_option_tgts_loc T Mb) :=
            setm tgts (size tws) (t, (m, i)) ;;
          ret (Some (th_eval T pp (enc t m i).1 (enc t m i).2, i))
      | [::] =>
          ret None
      end
    } ;
    [ SGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get (stcr_option_pp_loc T) ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put (stcr_option_pp_loc T) := Some pp ;;
               ret pp
           end ;;
      #put stcr_option_rev_loc := true ;;
      ret pp
    } ;
    [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
      revealed ← get stcr_option_rev_loc ;;
      #assert revealed ;;
      pp ← getSome (stcr_option_pp_loc T) ;;
      if b then
        tgts ← get (stcr_option_tgts_loc T Mb) ;;
        match getm tgts j with
        | Some (t0, (m0, i0)) =>
            let target := enc t0 m0 i0 in
            let candidate := enc t0 m ctr in
            ret (if target_class target.1 && target_class candidate.1 then
                   (candidate != target) &&
                   (th_eval T pp target.1 target.2 ==
                    th_eval T pp candidate.1 candidate.2)
                 else false)
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get (stcr_option_pp_loc T) ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put (stcr_option_pp_loc T) := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End Game.
End stcrp_option_strong.

Module tcrx.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section TCRXGame.
Context (T : thf) (target_class : th_T T -> bool)
        (partner : th_T T -> th_T T) (p : nat).

Definition XQUERY : nat := 1010.
Definition XGETPP : nat := 1011.
Definition XCHECK : nat := 1012.

Definition tcrx_pp_loc := mkloc 1010 (None : option (th_PP T)).
Definition tcrx_tgts_loc :=
  mkloc 1011 (emptym : {fmap nat → (th_T T × th_M T)}).
Definition tcrx_tws_loc := mkloc 1012 ([::] : seq (th_T T)).
Definition tcrx_rev_loc := mkloc 1013 (false : bool).

Definition I_TCRX :=
  [interface
    [ XQUERY ] : { th_T T × th_M T ~> th_N T } ;
    [ XGETPP ] : { 'unit ~> th_PP T } ;
    [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T }
  ].

(* Targets occupy distinct partner orbits in a static class. The intended
   partner is an involution preserving that class. After revelation, XCHECK
   accepts a different message at the target tweak or its partner with the
   same hash. EVAL is available only outside the whole static target class. *)
Definition TCRX_game (b : bool) : game I_TCRX :=
  [package [fmap tcrx_pp_loc ; tcrx_tgts_loc ; tcrx_tws_loc ; tcrx_rev_loc ] ;
    [ XQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert (target_class t) ;;
      revealed ← get tcrx_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get tcrx_tws_loc ;;
      #assert (size tws < p)%N ;;
      #assert (t \notin tws) ;;
      #assert (partner t \notin tws) ;;
      tgts ← get tcrx_tgts_loc ;;
      #put tcrx_tgts_loc := setm tgts (size tws) (t, m) ;;
      #put tcrx_tws_loc := rcons tws t ;;
      ppo ← get tcrx_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcrx_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    } ;
    [ XGETPP ] : { 'unit ~> th_PP T } (_) {
      ppo ← get tcrx_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcrx_pp_loc := Some pp ;;
               ret pp
           end ;;
      #put tcrx_rev_loc := true ;;
      ret pp
    } ;
    [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool } '(j, (t, m)) {
      revealed ← get tcrx_rev_loc ;;
      #assert revealed ;;
      pp ← getSome tcrx_pp_loc ;;
      if b then
        tgts ← get tcrx_tgts_loc ;;
        match getm tgts j with
        | Some (t0, m0) =>
            ret (target_class t && ((t == t0) || (t == partner t0)) &&
                 (m != m0) && (th_eval T pp t m == th_eval T pp t0 m0))
        | None => ret false
        end
      else
        ret false
    } ;
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      ppo ← get tcrx_pp_loc ;;
      pp ← match ppo with
           | Some pp => ret pp
           | None =>
               pp ← th_dPP T ;;
               #put tcrx_pp_loc := Some pp ;;
               ret pp
           end ;;
      ret (th_eval T pp t m)
    }
  ].

End TCRXGame.
End tcrx.

Module stateful_rom.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(* Stateful ROM callbacks contain only data and pure computations. In
   particular, failure does not hide the successor, and neither signer nor
   verifier owns a second oracle table. Coherence is proved in the backend. *)
Record stateful_rom_scheme := {
  sf_Sk : choice_type;
  sf_Pk : choice_type;
  sf_Setup : choice_type;
  sf_Msg : choice_type;
  sf_Sig : choice_type;
  sf_Hin : choice_type;
  sf_Hout : choice_type;
  sf_setup_valid : sf_Setup -> bool;
  sf_message_valid : sf_Msg -> bool;
  sf_hash_valid : sf_Hin -> bool;
  sf_keygen : sf_Setup -> dist (sf_Sk × sf_Pk);
  sf_digest : dist sf_Hout;
  sf_sign_next : sf_Sk -> sf_Msg -> sf_Sk;
  sf_sign_query : sf_Sk -> sf_Msg -> option sf_Hin;
  sf_sign_finish : sf_Sk -> sf_Msg -> sf_Hout -> option sf_Sig;
  sf_verify_query : sf_Pk -> sf_Msg -> sf_Sig -> option sf_Hin;
  sf_verify_finish : sf_Pk -> sf_Msg -> sf_Sig -> sf_Hout -> bool
}.

Definition GEN : nat := 1400.
Definition SIGN : nat := 1401.
Definition HASH : nat := 1402.
Definition FORGE : nat := 1403.

Definition sf_scnt_loc := mkloc 1402 (0 : nat).
Definition sf_hcnt_loc := mkloc 1403 (0 : nat).
Definition sf_done_loc := mkloc 1404 false.

Section Experiment.
Context (S : stateful_rom_scheme).

Definition sf_st_loc := mkloc 1400 (None : option (sf_Sk S × sf_Pk S)).
Definition sf_log_loc := mkloc 1401 ([::] : seq (sf_Msg S)).
Definition sf_rom_loc :=
  mkloc 1405 (emptym : chMap (sf_Hin S) (sf_Hout S)).
Definition sf_locations : Locations :=
  [fmap sf_st_loc; sf_log_loc; sf_scnt_loc; sf_hcnt_loc;
    sf_done_loc; sf_rom_loc].

Definition I_EUCMA_prefix :=
  [interface
    [ GEN ] : { sf_Setup S ~> sf_Pk S };
    [ SIGN ] : { sf_Msg S ~> 'option (sf_Sig S) };
    [ HASH ] : { sf_Hin S ~> 'option (sf_Hout S) }
  ].

Definition I_EUCMA :=
  [interface
    [ GEN ] : { sf_Setup S ~> sf_Pk S };
    [ SIGN ] : { sf_Msg S ~> 'option (sf_Sig S) };
    [ HASH ] : { sf_Hin S ~> 'option (sf_Hout S) };
    [ FORGE ] : { sf_Msg S × sf_Sig S ~> 'bool }
  ].

Definition shared_lookup (x : sf_Hin S) : raw_code (sf_Hout S) :=
  table ← get sf_rom_loc ;;
  match getm table x with
  | Some md => ret md
  | None =>
      md ← sf_digest S ;;
      #put sf_rom_loc := setm table x md ;;
      ret md
  end.

Definition gen_body (sp : sf_Setup S) : raw_code (sf_Pk S) :=
  #assert sf_setup_valid S sp ;;
  st ← get sf_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  '(sk, pk) ← sf_keygen S sp ;;
  #put sf_st_loc := Some (sk, pk) ;;
  ret pk.

(* Every admitted signing query is logged before validity or success is known,
   so a forgery on an attempted message never counts. *)
Definition sign_body (q_s : nat) (cm : sf_Msg S) :
    raw_code ('option (sf_Sig S)) :=
  st ← getSome sf_st_loc ;;
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  count ← get sf_scnt_loc ;;
  #assert (count < q_s) ;;
  #put sf_scnt_loc := count.+1 ;;
  log ← get sf_log_loc ;;
  #put sf_log_loc := cm :: log ;;
  if sf_message_valid S cm then
    #put sf_st_loc := Some (sf_sign_next S st.1 cm, st.2) ;;
    match sf_sign_query S st.1 cm with
    | None => ret None
    | Some x =>
        md ← shared_lookup x ;;
        ret (sf_sign_finish S st.1 cm md)
    end
  else ret None.

(* Only external calls spend q_h; repeats and domain refusals spend a slot. *)
Definition hash_body (q_h : nat) (x : sf_Hin S) :
    raw_code ('option (sf_Hout S)) :=
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  count ← get sf_hcnt_loc ;;
  #assert (count < q_h) ;;
  #put sf_hcnt_loc := count.+1 ;;
  if sf_hash_valid S x then
    md ← shared_lookup x ;;
    ret (Some md)
  else ret None.

Definition check_body (candidate : sf_Msg S × sf_Sig S) : raw_code 'bool :=
  st ← getSome sf_st_loc ;;
  done ← get sf_done_loc ;;
  #assert ~~ done ;;
  #put sf_done_loc := true ;;
  log ← get sf_log_loc ;;
  if sf_message_valid S candidate.1 then
    match sf_verify_query S st.2 candidate.1 candidate.2 with
    | None => ret false
    | Some x =>
        md ← shared_lookup x ;;
        ret (sf_verify_finish S st.2 candidate.1 candidate.2 md &&
             (candidate.1 \notin log))
    end
  else ret false.

(* Every read, parse and potentially partial sampler is common to both bits.
   The terminal lookup is outside q_h, giving q_h + q_s + 1 total lookups. *)
Definition forge_body (b : bool) (candidate : sf_Msg S × sf_Sig S) :
    raw_code 'bool :=
  verdict ← check_body candidate ;;
  ret (b && verdict).

Definition EUCMA_game (q_s q_h : nat) (b : bool) : game I_EUCMA.
Proof.
  notypeclasses refine [package sf_locations;
    [ GEN ] : { sf_Setup S ~> sf_Pk S } (sp) { gen_body sp };
    [ SIGN ] : { sf_Msg S ~> 'option (sf_Sig S) } (cm) { sign_body q_s cm };
    [ HASH ] : { sf_Hin S ~> 'option (sf_Hout S) } (x) { hash_body q_h x };
    [ FORGE ] : { sf_Msg S × sf_Sig S ~> 'bool } (c) { forge_body b c }
  ].
  ssprove_valid.
  all: unfold forge_body, check_body, hash_body, sign_body, gen_body,
    shared_lookup.
  all: ssprove_valid.
Defined.

Definition measure (c : raw_code (sf_Msg S × sf_Sig S)) : raw_code 'bool :=
  candidate ← c ;;
  opr (mkopsig FORGE (sf_Msg S × sf_Sig S) 'bool) candidate (fun b => ret b).

Lemma prefix_sub : fsubmap I_EUCMA_prefix I_EUCMA.
Proof.
  apply fhas_fsubmap => kv hkv.
  fmap_invert hkv; by fmap_solve.
Qed.

(* An EU-CMA adversary runs prefix code for its queries and returns one
   candidate forgery, which exactly one terminal FORGE call judges. The
   adversary cannot call FORGE itself or return its own success bit. *)
Definition canonical_forger (LA : Locations) (c : raw_code (sf_Msg S × sf_Sig S))
    (vc : ValidCode LA I_EUCMA_prefix c) : package I_EUCMA A_export.
Proof.
  notypeclasses refine [package LA;
    [ RUN.1 ] : { 'unit ~> 'bool } (_) { measure c }
  ].
  ssprove_valid.
  unfold measure.
  eapply valid_bind.
  - exact: valid_injectMap c prefix_sub vc.
  - move=> candidate.
    apply: valid_opr => [|v]; first by fmap_solve.
    exact: valid_ret.
Defined.

End Experiment.
End stateful_rom.

Module path_rom.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

(** Signing requests select a path. EU-CMA freshness is over messages alone.
   Every admitted signing attempt is logged, including failures. Preparation
   returns persistent successor state separately from the optional signature.
   A single shared table supplies the ROM to signing, verification and external
   queries. The terminal verifier executes identically in both experiments
   before the real/ideal bit gates its verdict. Preparation contains no heap
   access and must not compute an uncharged random-oracle digest. *)
Record path_rom_scheme := {
  ps_Sk : choice_type;
  ps_Pk : choice_type;
  ps_Setup : choice_type;
  ps_Msg : choice_type;
  ps_Sig : choice_type;
  ps_Aux : choice_type;
  ps_Hin : choice_type;
  ps_Hout : choice_type;
  ps_setup_valid : ps_Setup -> bool;
  ps_message_valid : ps_Msg -> bool;
  ps_hash_valid : ps_Hin -> bool;
  ps_keygen : ps_Setup -> dist (ps_Sk × ps_Pk);
  ps_digest : dist ps_Hout;
  ps_sign_prepare : ps_Sk -> ps_Msg -> bool ->
    dist (ps_Sk × ('option ps_Hin × ps_Aux));
  ps_sign_finish : ps_Aux -> option ps_Hout -> option ps_Sig;
  ps_verify_query : ps_Pk -> ps_Msg -> ps_Sig -> option ps_Hin;
  ps_verify_finish : ps_Pk -> ps_Msg -> ps_Sig -> option ps_Hout -> bool
}.

Definition GEN : nat := 3000.
Definition SIGN : nat := 3001.
Definition HASH : nat := 3002.
Definition FORGE : nat := 3003.
Definition ps_scnt_loc := mkloc 3002 (0 : nat).
Definition ps_hcnt_loc := mkloc 3003 (0 : nat).
Definition ps_done_loc := mkloc 3004 false.

Section Experiment.
Context (S : path_rom_scheme).

Definition ps_st_loc := mkloc 3000 (None : option (ps_Sk S × ps_Pk S)).
Definition ps_log_loc := mkloc 3001 ([::] : seq (ps_Msg S)).
Definition ps_rom_loc :=
  mkloc 3005 (emptym : chMap (ps_Hin S) (ps_Hout S)).
Definition ps_locations : Locations :=
  [fmap ps_st_loc; ps_log_loc; ps_scnt_loc; ps_hcnt_loc;
    ps_done_loc; ps_rom_loc].

Definition I_EUCMA_prefix :=
  [interface
    [ GEN ] : { ps_Setup S ~> ps_Pk S };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) }
  ].
Definition I_EUCMA :=
  [interface
    [ GEN ] : { ps_Setup S ~> ps_Pk S };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) };
    [ FORGE ] : { ps_Msg S × ps_Sig S ~> 'bool }
  ].

Definition shared_lookup (x : ps_Hin S) : raw_code (ps_Hout S) :=
  table ← get ps_rom_loc ;;
  match getm table x with
  | Some md => ret md
  | None =>
      md ← ps_digest S ;;
      #put ps_rom_loc := setm table x md ;;
      ret md
  end.

Definition optional_lookup (x : option (ps_Hin S)) :
    raw_code ('option (ps_Hout S)) :=
  match x with
  | None => ret None
  | Some x => md ← shared_lookup x ;; ret (Some md)
  end.

Definition gen_body (sp : ps_Setup S) : raw_code (ps_Pk S) :=
  #assert ps_setup_valid S sp ;;
  st ← get ps_st_loc ;;
  #assert ~~ isSome st ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  '(sk, pk) ← ps_keygen S sp ;;
  #put ps_st_loc := Some (sk, pk) ;;
  ret pk.

(* Every admitted signing query is logged before validity or success is known,
   so a forgery on an attempted message never counts in EU-CMA. *)
Definition sign_body (q_s : nat) (q : ps_Msg S × 'bool) :
    raw_code ('option (ps_Sig S)) :=
  st ← getSome ps_st_loc ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  count ← get ps_scnt_loc ;;
  #assert (count < q_s) ;;
  #put ps_scnt_loc := count.+1 ;;
  log ← get ps_log_loc ;;
  #put ps_log_loc := q.1 :: log ;;
  if ps_message_valid S q.1 then
    '(sk', (query, aux)) ← ps_sign_prepare S st.1 q.1 q.2 ;;
    #put ps_st_loc := Some (sk', st.2) ;;
    md ← optional_lookup query ;;
    ret (ps_sign_finish S aux md)
  else ret None.

(* Only external calls spend q_h; repeats and domain refusals spend a slot. *)
Definition hash_body (q_h : nat) (x : ps_Hin S) :
    raw_code ('option (ps_Hout S)) :=
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  count ← get ps_hcnt_loc ;;
  #assert (count < q_h) ;;
  #put ps_hcnt_loc := count.+1 ;;
  if ps_hash_valid S x then
    md ← shared_lookup x ;;
    ret (Some md)
  else ret None.

Definition check_body (candidate : ps_Msg S × ps_Sig S) : raw_code 'bool :=
  st ← getSome ps_st_loc ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  #put ps_done_loc := true ;;
  log ← get ps_log_loc ;;
  if ps_message_valid S candidate.1 then
    md ← optional_lookup
      (ps_verify_query S st.2 candidate.1 candidate.2) ;;
    ret (ps_verify_finish S st.2 candidate.1 candidate.2 md &&
         (candidate.1 \notin log))
  else ret false.

(* Every read, parse and potentially partial sampler is common to both bits.
   The terminal lookup is outside q_h, giving q_h + q_s + 1 total lookups. *)
Definition forge_body (b : bool) (candidate : ps_Msg S × ps_Sig S) :
    raw_code 'bool :=
  verdict ← check_body candidate ;;
  ret (b && verdict).

Definition EUCMA_game (q_s q_h : nat) (b : bool) : game I_EUCMA.
Proof.
  notypeclasses refine [package ps_locations;
    [ GEN ] : { ps_Setup S ~> ps_Pk S } (sp) { gen_body sp };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) } (q) {
      sign_body q_s q };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) } (x) {
      hash_body q_h x };
    [ FORGE ] : { ps_Msg S × ps_Sig S ~> 'bool } (c) {
      forge_body b c }
  ].
  ssprove_valid.
  all: unfold forge_body, check_body, hash_body, sign_body, gen_body,
    optional_lookup, shared_lookup.
  all: ssprove_valid.
Defined.

Definition measure (c : raw_code (ps_Msg S × ps_Sig S)) : raw_code 'bool :=
  candidate ← c ;;
  opr (mkopsig FORGE (ps_Msg S × ps_Sig S) 'bool) candidate
    (fun b => ret b).

Lemma prefix_sub : fsubmap I_EUCMA_prefix I_EUCMA.
Proof.
  apply fhas_fsubmap => kv hkv.
  fmap_invert hkv; by fmap_solve.
Qed.

(* An EU-CMA adversary runs prefix code for its queries and returns one
   candidate forgery, which exactly one terminal FORGE call judges. The
   adversary cannot call FORGE itself or return its own success bit. *)
Definition canonical_forger (LA : Locations)
    (c : raw_code (ps_Msg S × ps_Sig S))
    (vc : ValidCode LA I_EUCMA_prefix c) : package I_EUCMA A_export.
Proof.
  notypeclasses refine [package LA;
    [ RUN.1 ] : { 'unit ~> 'bool } (_) { measure c }
  ].
  ssprove_valid.
  unfold measure.
  eapply valid_bind.
  - exact: valid_injectMap c prefix_sub vc.
  - move=> candidate.
    apply: valid_opr => [|v]; first by fmap_solve.
    exact: valid_ret.
Defined.

End Experiment.

(** The second log records exactly the pairs returned by SIGN. A failed
    attempt consumes its slot and retains the state changes of [sign_body]
    without adding a pair. *)
Module logged.

Section Experiment.
Context (S : path_rom_scheme).

Definition returned_loc :=
  mkloc 5000 ([::] : seq (ps_Msg S × ps_Sig S)).

Definition locations : Locations :=
  unionm (ps_locations S) [fmap returned_loc].

(** The message includes its context in the SHRINCS instance. The requested
    path is encoded in the signature bytes and needs no separate field. *)
Definition freshness : Type :=
  seq (ps_Msg S) -> seq (ps_Msg S × ps_Sig S) ->
  (ps_Msg S × ps_Sig S) -> bool.

Definition suf_fresh : freshness :=
  fun _ returned candidate => candidate \notin returned.

Definition record_return (cm : ps_Msg S) (answer : option (ps_Sig S)) :
    raw_code ('option (ps_Sig S)) :=
  match answer with
  | None => ret None
  | Some sig =>
      returned ← get returned_loc ;;
      #put returned_loc := (cm, sig) :: returned ;;
      ret (Some sig)
  end.

Definition sign_with_log (q_s : nat) (q : ps_Msg S × 'bool) :
    raw_code ('option (ps_Sig S)) :=
  answer ← sign_body S q_s q ;;
  record_return q.1 answer.

(** Verification precedes the experiment bit even when [accept] rejects
    the candidate. Both logs are read on both bits. *)
Definition check_body (accept : freshness)
    (candidate : ps_Msg S × ps_Sig S) : raw_code 'bool :=
  st ← getSome (ps_st_loc S) ;;
  done ← get ps_done_loc ;;
  #assert ~~ done ;;
  #put ps_done_loc := true ;;
  attempts ← get (ps_log_loc S) ;;
  returned ← get returned_loc ;;
  if ps_message_valid S candidate.1 then
    md ← optional_lookup S
      (ps_verify_query S st.2 candidate.1 candidate.2) ;;
    ret (ps_verify_finish S st.2 candidate.1 candidate.2 md &&
      accept attempts returned candidate)
  else ret false.

Definition forge_body (accept : freshness) (bit : bool)
    (candidate : ps_Msg S × ps_Sig S) : raw_code 'bool :=
  verdict ← check_body accept candidate ;;
  ret (bit && verdict).

Definition experiment (accept : freshness) (q_s q_h : nat) (bit : bool) :
    game (I_EUCMA S).
Proof.
  notypeclasses refine [package locations;
    [ GEN ] : { ps_Setup S ~> ps_Pk S } (sp) {
      gen_body S sp };
    [ SIGN ] : { ps_Msg S × 'bool ~> 'option (ps_Sig S) } (q) {
      sign_with_log q_s q };
    [ HASH ] : { ps_Hin S ~> 'option (ps_Hout S) } (x) {
      hash_body S q_h x };
    [ FORGE ] : { ps_Msg S × ps_Sig S ~> 'bool } (candidate) {
      forge_body accept bit candidate }
  ].
  ssprove_valid.
  all: unfold forge_body, check_body, sign_with_log, record_return,
    gen_body, sign_body, hash_body, optional_lookup, shared_lookup.
  all: ssprove_valid.
Defined.

End Experiment.
End logged.

(** Strong unforgeability uses the same canonical forger and budgets as
    EU-CMA. It rejects a replay of any returned message-signature pair. *)
Definition SUF_game (S : path_rom_scheme) (q_s q_h : nat) (bit : bool) :
    game (I_EUCMA S) :=
  logged.experiment S (logged.suf_fresh S) q_s q_h bit.

End path_rom.

(** Interleaved target-subset resilience (ITSR) of a keyed hash. A new public
   game is needed because no existing game expresses subset coverage of
   random-key digests. The stateless message hash enters the proof through
   this standard-model notion, not as a random oracle, and the game has no
   evaluation oracle or query counter for it.
   The data are a keyed hash, an entry type, a map g from a key and a message
   to a set of entries, and a budget q. IQUERY samples a fresh key, logs it
   with the message and returns it, at most q times. ICHECK is terminal. It
   wins with a candidate that is new and whose entries all lie in the union
   of the logged entry sets. Both oracles do every aborting read and flag
   update before the real or ideal bit, which only gates the final answer.
   Independent keys may collide, so there is no uniqueness requirement. *)
Module itsr.

Import PackageNotation.
#[local] Close Scope Z_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section ITSRGame.
Context (F : khf) (E : ordType) (g : kh_K F -> kh_M F -> {fset E})
        (q : nat).

Definition IQUERY : nat := 3250.
Definition ICHECK : nat := 3251.

Definition itsr_log_loc := mkloc 3250 ([::] : seq (kh_K F × kh_M F)).
Definition itsr_count_loc := mkloc 3251 (0 : nat).
Definition itsr_done_loc := mkloc 3252 (false : bool).

Definition I_ITSR :=
  [interface
    [ IQUERY ] : { kh_M F ~> kh_K F } ;
    [ ICHECK ] : { kh_K F × kh_M F ~> 'bool }
  ].

(* The candidate wins when it is new and its entry set lies in the union of
   the logged entry sets. *)
Definition itsr_win (log : seq (kh_K F × kh_M F))
    (candidate : kh_K F × kh_M F) : bool :=
  (candidate \notin log) &&
  fsubset (g candidate.1 candidate.2)
    (\bigcup_(km <- log) g km.1 km.2)%fset.

(* Both oracles abort on the same conditions in both branches. The bit only
   gates the final answer. *)
Definition ITSR_game (b : bool) : game I_ITSR :=
  [package [fmap itsr_log_loc ; itsr_count_loc ; itsr_done_loc ] ;
    [ IQUERY ] : { kh_M F ~> kh_K F } (m) {
      done ← get itsr_done_loc ;;
      #assert ~~ done ;;
      count ← get itsr_count_loc ;;
      #assert (count < q)%N ;;
      #put itsr_count_loc := count.+1 ;;
      k ← kh_dK F ;;
      log ← get itsr_log_loc ;;
      #put itsr_log_loc := rcons log (k, m) ;;
      ret k
    } ;
    [ ICHECK ] : { kh_K F × kh_M F ~> 'bool } (candidate) {
      done ← get itsr_done_loc ;;
      #assert ~~ done ;;
      #put itsr_done_loc := true ;;
      log ← get itsr_log_loc ;;
      ret (b && itsr_win log candidate)
    }
  ].

End ITSRGame.
End itsr.
(** ** Signed static-class DSPR

    Ordinary SM-TCR and SM-PRE do not express the decisional second-preimage
    baseline required by OpenPRE. DSPR commits sixteen-byte inputs at distinct
    tweaks in a static target class, reveals the shared seed, and accepts one
    terminal guess. The baseline tests second-preimage existence over exactly
    the finite sixteen-byte domain. Its advantage is the positive part of the
    signed success difference for a candidate-producing prefix; the prefix
    cannot inspect or negate the terminal answer. EVAL excludes the whole
    target class. All aborting reads and phase checks precede the game bit. *)

Module byte_domain.

Definition byte_fin : finType :=
  HB.pack (word U8) (CanIsFinite (@ord_of_wordK 8)).

End byte_domain.

Module dspr.
Import GRing.Theory Num.Theory Order.POrderTheory.
#[local] Close Scope Z_scope.
#[local] Open Scope ring_scope.

Definition node : choice_type := chTuple ('word U8) 16.
Definition finite_node : finType :=
  [the finType of 16.-tuple byte_domain.byte_fin].

Definition second_preimage {X : finType} {Y : eqType} (f : X -> Y) (x : X) :=
  [exists z : X, (z != x) && (f z == f x)].

Section Game.
Context (T : thf) (encode : node -> th_M T)
    (target_class : th_T T -> bool) (p : nat).

Definition DQUERY : nat := 3200.
Definition DGETPP : nat := 3201.
Definition DCHECK : nat := 3202.
Definition DRUN : nat := 3203.

Definition pp_loc := mkloc 3210 (None : option (th_PP T)).
Definition targets_loc := mkloc 3211 (emptym : chMap 'nat (th_T T × node)).
Definition tweaks_loc := mkloc 3212 ([::] : seq (th_T T)).
Definition revealed_loc := mkloc 3213 false.
Definition done_loc := mkloc 3214 false.
Definition locations :=
  [fmap pp_loc; targets_loc; tweaks_loc; revealed_loc; done_loc].

Definition I_DSPR_prefix := [interface
  [ DQUERY ] : { th_T T × node ~> th_N T };
  [ DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T }
].
Definition I_DSPR := [interface
  [ DQUERY ] : { th_T T × node ~> th_N T };
  [ DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ DCHECK ] : { 'nat × 'bool ~> 'bool }
].
Definition candidate_export := [interface [ DRUN ] : { 'unit ~> 'nat × 'bool }].

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get pp_loc ;;
  match ppo with
  | Some pp => ret pp
  | None => pp ← th_dPP T ;; #put pp_loc := Some pp ;; ret pp
  end.

#[export] Instance get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations. ssprove_valid. Qed.

Definition has_second_preimage pp t (x : node) : bool :=
  @second_preimage finite_node _ (fun z => th_eval T pp t (encode z)) x.

(** All initialization, phase and terminal checks precede the bit. A missing
    target returns false on both sides; it never changes protocol aborts. *)
Definition check_body (b : bool) (candidate : nat * bool) : raw_code 'bool :=
  done ← get done_loc ;;
  #assert ~~ done ;;
  revealed ← get revealed_loc ;;
  #assert revealed ;;
  pp ← getSome pp_loc ;;
  targets ← get targets_loc ;;
  #put done_loc := true ;;
  match getm targets candidate.1 with
  | None => ret false
  | Some (t, x) =>
      let sp := has_second_preimage pp t x in
      ret (if b then sp == candidate.2 else sp)
  end.

#[export] Instance check_valid (I : Interface) b candidate :
  ValidCode locations I (check_body b candidate).
Proof. rewrite /check_body /locations. ssprove_valid. Qed.

Definition DSPR_game (b : bool) : game I_DSPR :=
  [package locations;
    [ DQUERY ] : { th_T T × node ~> th_N T } '(t, x) {
      done ← get done_loc ;; #assert ~~ done ;;
      #assert target_class t ;;
      revealed ← get revealed_loc ;; #assert ~~ revealed ;;
      tweaks ← get tweaks_loc ;;
      #assert (size tweaks < p)%nat ;; #assert t \notin tweaks ;;
      targets ← get targets_loc ;;
      #put targets_loc := setm targets (size tweaks) (t, x) ;;
      #put tweaks_loc := rcons tweaks t ;;
      pp ← get_pp ;; ret (th_eval T pp t (encode x))
    };
    [ DGETPP ] : { 'unit ~> th_PP T } (_) {
      done ← get done_loc ;; #assert ~~ done ;;
      pp ← get_pp ;; #put revealed_loc := true ;; ret pp
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      done ← get done_loc ;; #assert ~~ done ;;
      #assert ~~ target_class t ;;
      pp ← get_pp ;; ret (th_eval T pp t m)
    };
    [ DCHECK ] : { 'nat × 'bool ~> 'bool } (candidate) {
      check_body b candidate
    }
  ].

Definition measure (B : package I_DSPR_prefix candidate_export) :
    package I_DSPR A_export.
Proof.
notypeclasses refine [package (loc B);
  [ RUN.1 ] : { 'unit ~> 'bool } (_) {
    candidate ← resolve B (mkopsig DRUN 'unit ('nat × 'bool)) tt ;;
    opr (mkopsig DCHECK ('nat × 'bool) 'bool) candidate (fun b => ret b)
  }
].
ssprove_valid.
eapply valid_injectMap; last eapply valid_resolve; try exact: pack_valid.
- apply fhas_fsubmap => kv hkv. fmap_invert hkv; by fmap_solve.
- by fmap_solve.
Defined.

End Game.

Definition success_gap (G : bool -> nom_package) (A : nom_package) : R :=
  Num.max 0 (Pr' (A ∘ G true)%sep true - Pr' (A ∘ G false)%sep true).

Definition AdvOf {T : thf} (G : bool -> nom_package)
    (B : package (I_DSPR_prefix T) candidate_export) : R :=
  success_gap G (measure T B).

End dspr.

(* ------------------------------------------------------------------ *)
(** ** Classical random-oracle hash experiments

    The following games follow the concrete hash experiments above, in the
    same order. Their own evaluations and HASH share a lazy random-function
    table. HASH and evaluating CHECK calls share the enforced budget q;
    outside-class EVAL remains free. Target caps p are unchanged. Each
    experiment is a separate model, not a simultaneous composition of the
    hash assumptions into the full-scheme security theorem. *)

(** The lazy read preserves assigned values. A charge counts calls,
    including table hits, and refuses after the shared cap is exhausted. *)
Section Oracle.
Context (X Y : choice_type) (id : nat) (dY : dist Y).

Definition rom_map_loc := mkloc id (emptym : chMap X Y).

Definition rom_read (x : X) : raw_code Y :=
  table ← get rom_map_loc ;;
  match getm table x with
  | Some y => ret y
  | None =>
      y ← dY ;;
      #put rom_map_loc := setm table x y ;;
      ret y
  end.

#[export] Instance rom_read_valid (I : Interface) x :
  ValidCode [fmap rom_map_loc] I (rom_read x).
Proof.
rewrite /rom_read.
ssprove_valid.
Qed.

End Oracle.

Definition rom_count_loc (id : nat) := mkloc id (0 : nat).

(** Charge calls, including cache hits. Games invoke this before branching
    on their bit, so exhausting the budget aborts both branches alike. *)
Definition rom_charge (id q : nat) : raw_code 'unit :=
  count ← get (rom_count_loc id) ;;
  #assert (count < q)%nat ;;
  #put (rom_count_loc id) := count.+1 ;;
  ret tt.

#[export] Instance rom_charge_valid (I : Interface) id q :
  ValidCode [fmap rom_count_loc id] I (rom_charge id q).
Proof.
rewrite /rom_charge.
ssprove_valid.
Qed.

(** Independent finite sampling and map filling are used to complete
    the selected DSPR slice before testing the whole-function predicate. *)
Section SampleSeq.

Context {A : choice_type} (d : dist A).

Fixpoint sample_seq (n : nat) : raw_code (chList A) :=
  match n with
  | 0 => ret [::]
  | n'.+1 =>
      x ← d ;;
      xs ← sample_seq n' ;;
      ret (x :: xs)
  end.

#[export] Instance sample_seq_valid (L : Locations) (I : Interface) (n : nat) :
  ValidCode L I (sample_seq n).
Proof.
elim: n => [|n IH] /=.
- apply valid_ret.
- eapply valid_bind.
  + eapply valid_scheme, prog_valid.
  + move=> x; eapply valid_bind; [exact: IH | move=> xs; apply valid_ret].
Qed.

End SampleSeq.

Section FillCode.

Context {K D : choice_type} (d : dist D).

Definition fill_code (js : seq K) (m0 : chMap K D) : raw_code (chMap K D) :=
  ys ← sample_seq d (size js) ;;
  ret (foldl (fun m kv => setm m kv.1 kv.2) m0 (zip js ys)).

#[export] Instance fill_code_valid (L : Locations) (I : Interface)
    (js : seq K) (m0 : chMap K D) : ValidCode L I (fill_code js m0).
Proof.
apply valid_bind.
- exact: sample_seq_valid.
- move=> ys; apply valid_ret.
Qed.

End FillCode.

(** Random-oracle SM-TCR. Target selection, reservation, revelation and
    the different-message win test follow SMTCR_game. HASH and evaluating
    CHECK share q. CHECK charges once, reads the candidate and cached
    target, then branches on the bit. Outside-class EVAL stays free. *)

Module smtcr_rom.

Import smtcr.

Definition HASH : nat := 4102.

Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) 4100.
Definition count_id : nat := 4101.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap tcr_pp_loc T; tcr_tgts_loc T; tcr_tws_loc T;
  tcr_rev_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) 4100 (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (tcr_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (tcr_pp_loc T) := Some pp ;;
      ret pp
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) : ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_SMTCR_rom := [interface
  [ TQUERY ] : { th_T T × th_M T ~> th_N T };
  [ GETPP ] : { 'unit ~> th_PP T };
  [ CHECK ] : { 'nat × th_M T ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

Definition query_body (t : th_T T) (m : th_M T) : raw_code (th_N T) :=
  #assert (C t) ;;
  revealed ← get tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (t \notin tws) ;;
  tgts ← get (tcr_tgts_loc T) ;;
  #put (tcr_tgts_loc T) := setm tgts (size tws) (t, m) ;;
  #put (tcr_tws_loc T) := rcons tws t ;;
  pp ← get_pp ;;
  read_hash ((pp, t), m).

Definition check_body (b : bool) (j : nat) (m : th_M T) : raw_code 'bool :=
  revealed ← get tcr_rev_loc ;;
  #assert revealed ;;
  tgts ← get (tcr_tgts_loc T) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, m0) =>
      rom_charge count_id q ;;
      pp ← get_pp ;;
      y ← read_hash ((pp, t0), m) ;;
      y0 ← read_hash ((pp, t0), m0) ;;
      ret (if b then (m != m0) && (y == y0) else false)
  end.

Lemma query_body_valid (I : Interface) t m :
  ValidCode locations I (query_body t m).
Proof.
rewrite /query_body.
ssprove_valid.
- exact: get_pp_valid.
- exact: read_hash_valid.
Qed.

Lemma check_body_valid (I : Interface) b j m :
  ValidCode locations I (check_body b j m).
Proof.
rewrite /check_body.
ssprove_valid.
- exact: charge_valid.
- exact: get_pp_valid.
- exact: read_hash_valid.
- exact: read_hash_valid.
Qed.

(* The helper validity lemmas are deliberately not typeclass instances:
   eager package inference searches through the opaque lazy-table code.
   Refine the package first, then discharge validity explicitly below. *)
Definition SMTCR_rom (b : bool) : game I_SMTCR_rom.
Proof.
notypeclasses refine [package locations;
  [ TQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert (C t) ;;
    revealed ← get tcr_rev_loc ;;
    #assert ~~ revealed ;;
    tws ← get (tcr_tws_loc T) ;;
    #assert (size tws < p)%nat ;;
    #assert (t \notin tws) ;;
    tgts ← get (tcr_tgts_loc T) ;;
    #put (tcr_tgts_loc T) := setm tgts (size tws) (t, m) ;;
    #put (tcr_tws_loc T) := rcons tws t ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ GETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put tcr_rev_loc := true ;;
    ret pp
  };
  [ CHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
    revealed ← get tcr_rev_loc ;;
    #assert revealed ;;
    tgts ← get (tcr_tgts_loc T) ;;
    match getm tgts j with
    | None => ret false
    | Some (t0, m0) =>
        rom_charge count_id q ;;
        pp ← get_pp ;;
        y ← read_hash ((pp, t0), m) ;;
        y0 ← read_hash ((pp, t0), m0) ;;
        ret (if b then (m != m0) && (y == y0) else false)
    end
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ (C t) ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ HASH ] : { hash_input ~> th_N T } (x) {
    rom_charge count_id q ;;
    read_hash x
  }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: check_body_valid |
  exact: get_pp_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

End Game.
End smtcr_rom.

(** Random-oracle SM-PRE follows SMPRE_game's message commitment order
    and pre_* state. Every evaluation shares the lazy table. An evaluating
    PCHECK charges once, reads the candidate and recorded message, then
    branches on the bit. Outside-class EVAL stays free. *)

Module smpre_rom.

Import smpre.
Definition HASH : nat := 4302.
Definition pre_map_id : nat := 4310.
Definition pre_count_id : nat := 4311.

Section Game.
Context (T : thf) (C : th_T T -> bool) (p q : nat).

Definition pre_map_loc := rom_map_loc ((th_PP T × th_T T) × th_M T) (th_N T) pre_map_id.
Definition pre_count_loc := rom_count_loc pre_count_id.
Definition locations :=
  [fmap pre_pp_loc T; pre_tgts_loc T; pre_tws_loc T; pre_rev_loc;
    pre_map_loc; pre_count_loc].

Definition pre_read (x : ((th_PP T × th_T T) × th_M T)) : raw_code (th_N T) :=
  rom_read ((th_PP T × th_T T) × th_M T) (th_N T) pre_map_id (th_dN T) x.
Definition pre_charge : raw_code unit := rom_charge pre_count_id q.
Definition pre_get_pp : raw_code (th_PP T) :=
  ppo ← get (pre_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None => pp ← th_dPP T ;; #put (pre_pp_loc T) := Some pp ;; ret pp
  end.

#[export] Instance pre_read_valid (I : Interface) x : ValidCode locations I (pre_read x).
Proof. rewrite /pre_read /rom_read /locations /pre_map_loc; ssprove_valid. Qed.
#[export] Instance pre_seed_valid (I : Interface) : ValidCode locations I pre_get_pp.
Proof. rewrite /pre_get_pp /locations; ssprove_valid. Qed.
#[export] Instance pre_charge_valid (I : Interface) : ValidCode locations I pre_charge.
Proof. rewrite /pre_charge /rom_charge /locations /pre_count_loc; ssprove_valid. Qed.

Definition I_SMPRE_rom := [interface
  [ PQUERY ] : { th_T T ~> th_N T };
  [ PGETPP ] : { 'unit ~> th_PP T };
  [ PCHECK ] : { 'nat × th_M T ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { ((th_PP T × th_T T) × th_M T) ~> th_N T }
].

(* Explicit validity keeps typeclass search bounded through the five
   oracles and the dependent target-lookup branches. *)
Definition SMPRE_rom (b : bool) : game I_SMPRE_rom.
Proof.
notypeclasses refine [package locations;
  [ PQUERY ] : { th_T T ~> th_N T } (t) {
    #assert (C t) ;;
    revealed ← get pre_rev_loc ;;
    #assert ~~ revealed ;;
    tws ← get (pre_tws_loc T) ;;
    #assert (size tws < p)%nat ;;
    #assert (t \notin tws) ;;
    x ← th_dM T ;;
    tgts ← get (pre_tgts_loc T) ;;
    #put (pre_tgts_loc T) := setm tgts (size tws) (t, x) ;;
    #put (pre_tws_loc T) := rcons tws t ;;
    pp ← pre_get_pp ;;
    pre_read ((pp, t), x)
  };
  [ PGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← pre_get_pp ;;
    #put pre_rev_loc := true ;;
    ret pp
  };
  [ PCHECK ] : { 'nat × th_M T ~> 'bool } '(j, m) {
    revealed ← get pre_rev_loc ;;
    #assert revealed ;;
    tgts ← get (pre_tgts_loc T) ;;
    match getm tgts j with
    | Some (t0, x0) =>
        pp ← pre_get_pp ;;
        pre_charge ;;
        y ← pre_read ((pp, t0), m) ;;
        y0 ← pre_read ((pp, t0), x0) ;;
        ret (if b then y == y0 else false)
    | None => ret false
    end
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ C t ;;
    pp ← pre_get_pp ;;
    pre_read ((pp, t), m)
  };
  [ HASH ] : { ((th_PP T × th_T T) × th_M T) ~> th_N T } (x) {
    pre_charge ;; pre_read x
  }
].
ssprove_valid.
all: first [exact: pre_read_valid | exact: pre_seed_valid | exact: pre_charge_valid].
Defined.

End Game.
End smpre_rom.

(** Random-oracle SM-UD replaces th_eval in SMUD_game by the shared
    lazy table. HASH accepts an explicit public seed and charges q. The
    cap p, distinct-tweak reservation and revelation rule are unchanged;
    outside-class EVAL stays free. *)

Module smud_rom.

Import smud.

Definition HASH : nat := 4002.

Section Game.
Context (T : thf) (target_class : th_T T -> bool) (p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) 4000.
Definition count_loc := rom_count_loc 4001.
Definition locations :=
  [fmap ud_pp_loc T; ud_tws_loc T; ud_rev_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) 4000 (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (ud_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (ud_pp_loc T) := Some pp ;;
      ret pp
  end.

#[export] Instance read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof.
rewrite /read_hash /rom_read /locations /map_loc.
ssprove_valid.
Qed.

#[export] Instance get_pp_valid (I : Interface) :
  ValidCode locations I get_pp.
Proof.
rewrite /get_pp /locations.
ssprove_valid.
Qed.

#[export] Instance charge_valid (I : Interface) :
  ValidCode locations I (rom_charge 4001 q).
Proof.
rewrite /rom_charge /locations /count_loc.
ssprove_valid.
Qed.

Definition I_SMUD_rom := [interface
  [ UQUERY ] : { th_T T ~> th_N T };
  [ UGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

Definition SMUD_rom (b : bool) : game I_SMUD_rom :=
  [package locations;
    [ UQUERY ] : { th_T T ~> th_N T } (t) {
      #assert (target_class t) ;;
      revealed ← get ud_rev_loc ;;
      #assert ~~ revealed ;;
      tws ← get (ud_tws_loc T) ;;
      #assert (size tws < p)%nat ;;
      #assert (t \notin tws) ;;
      #put (ud_tws_loc T) := rcons tws t ;;
      if b then
        pp ← get_pp ;;
        x ← th_dM T ;;
        read_hash ((pp, t), x)
      else
        y ← th_dN T ;;
        ret y
    };
    [ UGETPP ] : { 'unit ~> th_PP T } (_) {
      pp ← get_pp ;;
      #put ud_rev_loc := true ;;
      ret pp
    };
    [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
      #assert ~~ (target_class t) ;;
      pp ← get_pp ;;
      read_hash ((pp, t), m)
    };
    [ HASH ] : { hash_input ~> th_N T } (x) {
      rom_charge 4001 q ;;
      read_hash x
    }
  ].

End Game.
End smud_rom.

(** Random-oracle grinding uses one shared lazy table. Its internal bounded
    search is free; HASH and evaluating SCHECK share q, including cache hits.
    Raw-tweak reservation and exhaustion aborts match STCRP_game. *)

Module grind_scan.

Section Search.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool).
Context (read : th_T T * th_M T -> raw_code (th_N T)).

Fixpoint search (t : th_T T) (m : Mb) (cs : seq nat) :
    raw_code (option (th_N T * nat)) :=
  match cs with
  | [::] => ret None
  | i :: rest =>
      let x := enc t m i in
      if C x.1 then
        y ← read x ;;
        if prp y then ret (Some (y, i)) else search t m rest
      else search t m rest
  end.

Lemma search_valid (L : Locations) (I : Interface)
    (hr : forall x, ValidCode L I (read x)) t m cs :
  ValidCode L I (search t m cs).
Proof.
elim: cs => [|i cs ih]; cbn [search]; first exact: valid_ret.
case: (C (enc t m i).1); last exact: ih.
apply: valid_bind.
move=> y; case: (prp y); [exact: valid_ret | exact: ih].
Qed.

End Search.
End grind_scan.

Module stcrp_rom.

Import stcrp.

Definition HASH : nat := 4902.
Definition map_id : nat := 4100.
Definition count_id : nat := 4101.

Section Game.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap smtcr.tcr_pp_loc T;
  stcrp_option.stcr_option_tgts_loc T Mb; smtcr.tcr_tws_loc T; smtcr.tcr_rev_loc;
  map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) map_id (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (smtcr.tcr_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (smtcr.tcr_pp_loc T) := Some pp ;;
      ret pp
  end.

Definition search pp t m cs :=
  grind_scan.search T C Mb enc prp
    (fun x => read_hash ((pp, x.1), x.2)) t m cs.

Definition query_body (t : th_T T) (m : Mb) :
    raw_code (th_N T * nat) :=
  #assert (C t) ;;
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (smtcr.tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (t \notin tws) ;;
  pp ← get_pp ;;
  found ← search pp t m (iota 0 cap) ;;
  match found with
  | Some (y, i) =>
      tgts ← get (stcrp_option.stcr_option_tgts_loc T Mb) ;;
      #put (stcrp_option.stcr_option_tgts_loc T Mb) := setm tgts (size tws) (t, (m, i)) ;;
      #put (smtcr.tcr_tws_loc T) := rcons tws t ;;
      ret (y, i)
  | None =>
      #assert false ;;
      y ← read_hash ((pp, (enc t m 0).1), (enc t m 0).2) ;;
      ret (y, 0)
  end.

Definition check_body (b : bool) j (m : Mb) ctr : raw_code 'bool :=
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert revealed ;;
  tgts ← get (stcrp_option.stcr_option_tgts_loc T Mb) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, (m0, i0)) =>
      let target := enc t0 m0 i0 in
      let candidate := enc t0 m ctr in
      if C target.1 && C candidate.1 && (m != m0) then
        rom_charge count_id q ;;
        pp ← get_pp ;;
        y ← read_hash ((pp, candidate.1), candidate.2) ;;
        y0 ← read_hash ((pp, target.1), target.2) ;;
        ret (if b then y == y0 else false)
      else ret false
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Lemma search_valid (I : Interface) pp t m cs :
  ValidCode locations I (search pp t m cs).
Proof.
apply: grind_scan.search_valid => x.
exact: read_hash_valid.
Qed.

Lemma query_body_valid (I : Interface) t m :
  ValidCode locations I (query_body t m).
Proof.
rewrite /query_body.
ssprove_valid.
- exact: get_pp_valid.
- exact: search_valid.
- exact: read_hash_valid.
Qed.

Lemma check_body_valid (I : Interface) b j m ctr :
  ValidCode locations I (check_body b j m ctr).
Proof.
rewrite /check_body.
ssprove_valid.
all: first [exact: charge_valid | exact: get_pp_valid | exact: read_hash_valid].
Qed.

Definition I_STCRP_rom := [interface
  [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat };
  [ SGETPP ] : { 'unit ~> th_PP T };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool };
  [ HASH ] : { hash_input ~> th_N T }
].

(** The concrete raw-tweak game's reservation, cap and exhaustion abort
    are unchanged. HASH is added; SCHECK charges once after its pure
    structural test, before the bit. There is no EVAL oracle. The bound
    will require p <= 1: at p >= 2 distinct raw tweaks may encode the same
    anchor, admitting the returned-target birthday attack. *)
Definition STCRP_rom (b : bool) : game I_STCRP_rom.
Proof.
notypeclasses refine [package locations;
  [ SQUERY ] : { th_T T × Mb ~> th_N T × 'nat } '(t, m) {
    query_body t m
  };
  [ SGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put smtcr.tcr_rev_loc := true ;;
    ret pp
  };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
    check_body b j m ctr
  };
  [ HASH ] : { hash_input ~> th_N T } (x) {
    rom_charge count_id q ;;
    read_hash x
  }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: check_body_valid |
  exact: get_pp_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

End Game.
End stcrp_rom.

(** Random-oracle PRF replaces real evaluations by a lazy table indexed
    by key and message. HASH reads it at an explicit key and charges q.
    FQUERY retains its distinct-message rule and cap p. Only the real
    branch samples the hidden key; protocol guards precede the bit. *)

Module prf_rom.

Import prf.

Definition HASH : nat := 4102.

Section Game.
Context (F : khf).

Definition hash_input : choice_type := kh_K F × kh_M F.
Definition map_loc := rom_map_loc hash_input (kh_N F) 4100.
Definition count_loc := rom_count_loc 4101.
Definition locations :=
  [fmap prf_k_loc F; prf_qs_loc F; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (kh_N F) :=
  rom_read hash_input (kh_N F) 4100 (kh_dN F) x.

Definition get_key : raw_code (kh_K F) :=
  ko ← get (prf_k_loc F) ;;
  match ko with
  | Some k => ret k
  | None =>
      k ← kh_dK F ;;
      #put (prf_k_loc F) := Some k ;;
      ret k
  end.

#[export] Instance read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

#[export] Instance get_key_valid (I : Interface) :
  ValidCode locations I get_key.
Proof. rewrite /get_key /locations; ssprove_valid. Qed.

#[export] Instance charge_valid (I : Interface) q :
  ValidCode locations I (rom_charge 4101 q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_PRF_rom := [interface
  [ FQUERY ] : { kh_M F ~> kh_N F };
  [ HASH ] : { hash_input ~> kh_N F }
].

Definition PRF_rom (p q : nat) (b : bool) : game I_PRF_rom :=
  [package locations;
    [ FQUERY ] : { kh_M F ~> kh_N F } (m) {
      ms ← get (prf_qs_loc F) ;;
      #assert (size ms < p)%nat ;;
      #assert (m \notin ms) ;;
      #put (prf_qs_loc F) := rcons ms m ;;
      if b then
        k ← get_key ;;
        read_hash (k, m)
      else
        y ← kh_dN F ;;
        ret y
    };
    [ HASH ] : { hash_input ~> kh_N F } (x) {
      rom_charge 4101 q ;;
      read_hash x
    }
  ].

End Game.
End prf_rom.

(** Random-oracle option grinding preserves anchor reservation even on
    exhaustion. SQUERY returns None directly, without conditioning on search
    success. Outside-class EVAL remains free. *)

Module stcrp_option_rom.

Import stcrp_option.

Definition HASH : nat := 4802.
Definition map_id : nat := 4100.
Definition count_id : nat := 4101.

Section Game.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap smtcr.tcr_pp_loc T;
  stcr_option_tgts_loc T Mb; smtcr.tcr_tws_loc T; smtcr.tcr_rev_loc;
  map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) map_id (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (smtcr.tcr_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (smtcr.tcr_pp_loc T) := Some pp ;;
      ret pp
  end.

Definition search pp t m cs :=
  grind_scan.search T C Mb enc prp
    (fun x => read_hash ((pp, x.1), x.2)) t m cs.

Definition query_body (t : th_T T) (m : Mb) :
    raw_code (option (th_N T * nat)) :=
  #assert (C t) ;;
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert ~~ revealed ;;
  tws ← get (smtcr.tcr_tws_loc T) ;;
  #assert (size tws < p)%nat ;;
  #assert (anchor t \notin tws) ;;
  #put (smtcr.tcr_tws_loc T) := rcons tws (anchor t) ;;
  pp ← get_pp ;;
  found ← search pp t m (iota 0 cap) ;;
  match found with
  | Some (y, i) =>
      tgts ← get (stcr_option_tgts_loc T Mb) ;;
      #put (stcr_option_tgts_loc T Mb) := setm tgts (size tws) (t, (m, i)) ;;
      ret (Some (y, i))
  | None => ret None
  end.

Definition check_body (b : bool) j (m : Mb) ctr : raw_code 'bool :=
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert revealed ;;
  pp ← getSome (smtcr.tcr_pp_loc T) ;;
  tgts ← get (stcr_option_tgts_loc T Mb) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, (m0, i0)) =>
      let target := enc t0 m0 i0 in
      let candidate := enc t0 m ctr in
      if C target.1 && C candidate.1 && (m != m0) then
        rom_charge count_id q ;;
        y ← read_hash ((pp, candidate.1), candidate.2) ;;
        y0 ← read_hash ((pp, target.1), target.2) ;;
        ret (if b then y == y0 else false)
      else ret false
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Lemma search_valid (I : Interface) pp t m cs :
  ValidCode locations I (search pp t m cs).
Proof.
apply: grind_scan.search_valid => x.
exact: read_hash_valid.
Qed.

Lemma query_body_valid (I : Interface) t m :
  ValidCode locations I (query_body t m).
Proof.
rewrite /query_body.
ssprove_valid.
- exact: get_pp_valid.
- exact: search_valid.
Qed.

Lemma check_body_valid (I : Interface) b j m ctr :
  ValidCode locations I (check_body b j m ctr).
Proof.
rewrite /check_body.
ssprove_valid.
all: first [exact: charge_valid | exact: read_hash_valid].
Qed.

Definition I_STCRP_option_rom := [interface
  [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) };
  [ SGETPP ] : { 'unit ~> th_PP T };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

(** The concrete option game's anchor reservation, cap and None outcome
    are unchanged. Only hash evaluation is replaced by the shared random
    table, with HASH added and evaluating SCHECK charged before the bit. *)
Definition STCRP_option_rom (b : bool) : game I_STCRP_option_rom.
Proof.
notypeclasses refine [package locations;
  [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } '(t, m) {
    query_body t m
  };
  [ SGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put smtcr.tcr_rev_loc := true ;;
    ret pp
  };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
    check_body b j m ctr
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ (C t) ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ HASH ] : { hash_input ~> th_N T } (x) {
    rom_charge count_id q ;;
    read_hash x
  }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: check_body_valid |
  exact: get_pp_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

End Game.
End stcrp_option_rom.

(** The strong check charges a distinct encoded candidate even on the
    target digest. It shares the ordinary option game's search and table. *)
Module stcrp_option_strong_rom.

Import stcrp_option stcrp_option_rom.

Section Game.
Context (T : thf) (C : th_T T -> bool) (Mb : choice_type)
  (anchor : th_T T -> th_T T)
  (enc : th_T T -> Mb -> nat -> th_T T * th_M T)
  (prp : th_N T -> bool) (cap p q : nat).

Definition check_body (b : bool) j (m : Mb) ctr : raw_code 'bool :=
  revealed ← get smtcr.tcr_rev_loc ;;
  #assert revealed ;;
  pp ← getSome (smtcr.tcr_pp_loc T) ;;
  tgts ← get (stcr_option_tgts_loc T Mb) ;;
  match getm tgts j with
  | None => ret false
  | Some (t0, (m0, i0)) =>
      let target := enc t0 m0 i0 in
      let candidate := enc t0 m ctr in
      if C target.1 && C candidate.1 && (candidate != target) then
        rom_charge count_id q ;;
        y ← read_hash T ((pp, candidate.1), candidate.2) ;;
        y0 ← read_hash T ((pp, target.1), target.2) ;;
        ret (if b then y == y0 else false)
      else ret false
  end.

Lemma check_body_valid (I : Interface) b j m ctr :
  ValidCode (locations T Mb) I (check_body b j m ctr).
Proof.
rewrite /check_body.
ssprove_valid.
all: first [exact: charge_valid | exact: read_hash_valid].
Qed.

Definition STCRP_option_strong_rom (b : bool) :
    game (I_STCRP_option_rom T Mb).
Proof.
notypeclasses refine [package (locations T Mb);
  [ SQUERY ] : { th_T T × Mb ~> 'option (th_N T × 'nat) } '(t, m) {
    query_body T C Mb anchor enc prp cap p t m
  };
  [ SGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp T ;;
    #put smtcr.tcr_rev_loc := true ;;
    ret pp
  };
  [ SCHECK ] : { 'nat × (Mb × 'nat) ~> 'bool } '(j, (m, ctr)) {
    check_body b j m ctr
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ (C t) ;;
    pp ← get_pp T ;;
    read_hash T ((pp, t), m)
  };
  [ HASH ] : { hash_input T ~> th_N T } (x) {
    rom_charge count_id q ;;
    read_hash T x
  }
].
ssprove_valid.
all: first [exact: query_body_valid | exact: check_body_valid |
  exact: get_pp_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

End Game.
End stcrp_option_strong_rom.

(** Random-oracle TCRX preserves partner-orbit reservation, cap p and
    the win test of TCRX_game. XCHECK evaluates only after its class, orbit
    and different-message tests pass. It charges one candidate evaluation,
    reads the cached target and then branches on the bit. HASH shares q;
    outside-class EVAL stays free. *)

Module tcrx_rom.

Import tcrx.

Definition HASH : nat := 4302.
Definition map_id : nat := 4300.
Definition count_id : nat := 4301.

Section Game.
Context (T : thf) (C : th_T T -> bool)
  (partner : th_T T -> th_T T) (p q : nat).

Definition hash_input : choice_type := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap tcrx_pp_loc T; tcrx_tgts_loc T;
  tcrx_tws_loc T; tcrx_rev_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (th_N T) :=
  rom_read hash_input (th_N T) map_id (th_dN T) x.

Definition get_pp : raw_code (th_PP T) :=
  ppo ← get (tcrx_pp_loc T) ;;
  match ppo with
  | Some pp => ret pp
  | None =>
      pp ← th_dPP T ;;
      #put (tcrx_pp_loc T) := Some pp ;;
      ret pp
  end.

Lemma read_hash_valid (I : Interface) x :
  ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma get_pp_valid (I : Interface) : ValidCode locations I get_pp.
Proof. rewrite /get_pp /locations; ssprove_valid. Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_TCRX_rom := [interface
  [ XQUERY ] : { th_T T × th_M T ~> th_N T };
  [ XGETPP ] : { 'unit ~> th_PP T };
  [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].

(* As in SMTCR_rom, explicit validity avoids typeclass search through
   opaque lazy-table helpers. *)
Definition TCRX_rom (b : bool) : game I_TCRX_rom.
Proof.
notypeclasses refine [package locations;
  [ XQUERY ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert (C t) ;;
    revealed ← get tcrx_rev_loc ;;
    #assert ~~ revealed ;;
    tws ← get (tcrx_tws_loc T) ;;
    #assert (size tws < p)%nat ;;
    #assert (t \notin tws) ;;
    #assert (partner t \notin tws) ;;
    tgts ← get (tcrx_tgts_loc T) ;;
    #put (tcrx_tgts_loc T) := setm tgts (size tws) (t, m) ;;
    #put (tcrx_tws_loc T) := rcons tws t ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ XGETPP ] : { 'unit ~> th_PP T } (_) {
    pp ← get_pp ;;
    #put tcrx_rev_loc := true ;;
    ret pp
  };
  [ XCHECK ] : { 'nat × (th_T T × th_M T) ~> 'bool } '(j, (t, m)) {
    revealed ← get tcrx_rev_loc ;;
    #assert revealed ;;
    pp ← getSome (tcrx_pp_loc T) ;;
    tgts ← get (tcrx_tgts_loc T) ;;
    match getm tgts j with
    | None => ret false
    | Some (t0, m0) =>
        if C t && ((t == t0) || (t == partner t0)) && (m != m0) then
          rom_charge count_id q ;;
          y ← read_hash ((pp, t), m) ;;
          y0 ← read_hash ((pp, t0), m0) ;;
          ret (if b then y == y0 else false)
        else ret false
    end
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t, m) {
    #assert ~~ (C t) ;;
    pp ← get_pp ;;
    read_hash ((pp, t), m)
  };
  [ HASH ] : { hash_input ~> th_N T } (x) {
    rom_charge count_id q ;;
    read_hash x
  }
].
ssprove_valid.
all: first [exact: get_pp_valid | exact: read_hash_valid | exact: charge_valid].
Defined.

End Game.
End tcrx_rom.

(** Random-oracle ITSR preserves ITSR_game's key-only IQUERY, cap p,
    terminal ICHECK and subset-coverage win test. A pure parser consumes
    each shared lazy-table output. HASH exposes the full output at (key,
    message); it and ICHECK share one budget q. ICHECK charges its candidate
    read, including cache hits, before the bit. Reads of the logged pairs
    are internal and uncharged. All three oracles refuse after ICHECK;
    all reads, sampling, guards and flag updates precede the game bit. *)

Module itsr_rom.

Import itsr.

Definition HASH : nat := 4502.
Definition map_id : nat := 4500.
Definition count_id : nat := 4501.

Section Game.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E})
  (p q : nat).

Definition hash_input : choice_type := kh_K F × kh_M F.
Definition map_loc := rom_map_loc hash_input (kh_N F) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := [fmap itsr_log_loc F; itsr_count_loc;
  itsr_done_loc; map_loc; count_loc].

Definition read_hash (x : hash_input) : raw_code (kh_N F) :=
  rom_read hash_input (kh_N F) map_id (kh_dN F) x.

Fixpoint read_entries (log : seq hash_input) : raw_code {fset E} :=
  match log with
  | [::] => ret fset0
  | x :: rest =>
      y ← read_hash x ;;
      entries ← read_entries rest ;;
      ret (parse x.2 y `|` entries)%fset
  end.

Lemma read_hash_valid (I : Interface) x : ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.

Lemma read_entries_valid (I : Interface) log :
  ValidCode locations I (read_entries log).
Proof.
elim: log => [|x log ih]; cbn [read_entries]; first exact: valid_ret.
apply: valid_bind; first exact: read_hash_valid.
move=> y; apply: (valid_bind _ _ _ _ (read_entries log)).
by move=> entries; apply: valid_ret.
Qed.

Lemma charge_valid (I : Interface) :
  ValidCode locations I (rom_charge count_id q).
Proof. rewrite /rom_charge /locations /count_loc; ssprove_valid. Qed.

Definition I_ITSR_rom := [interface
  [ IQUERY ] : { kh_M F ~> kh_K F };
  [ ICHECK ] : { hash_input ~> 'bool };
  [ HASH ] : { hash_input ~> kh_N F }
].

(* Explicit validity avoids searching through recursive log evaluation. *)
Definition ITSR_rom (b : bool) : game I_ITSR_rom.
Proof.
notypeclasses refine [package locations;
  [ IQUERY ] : { kh_M F ~> kh_K F } (m) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    count ← get itsr_count_loc ;;
    #assert (count < p)%nat ;;
    #put itsr_count_loc := count.+1 ;;
    k ← kh_dK F ;;
    log ← get (itsr_log_loc F) ;;
    #put (itsr_log_loc F) := rcons log (k, m) ;;
    ret k
  };
  [ ICHECK ] : { hash_input ~> 'bool } (candidate) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    #put itsr_done_loc := true ;;
    log ← get (itsr_log_loc F) ;;
    rom_charge count_id q ;;
    y ← read_hash candidate ;;
    entries ← read_entries log ;;
    ret (b && (candidate \notin log) && fsubset (parse candidate.2 y) entries)
  };
  [ HASH ] : { hash_input ~> kh_N F } (x) {
    done ← get itsr_done_loc ;;
    #assert ~~ done ;;
    rom_charge count_id q ;;
    read_hash x
  }
].
ssprove_valid.
all: first [exact: read_hash_valid | exact: read_entries_valid | exact: charge_valid].
Defined.

End Game.
End itsr_rom.

(** Random-oracle DSPR preserves DSPR_game's reservation, reveal and
    single terminal-check protocol. DQUERY, outside-class EVAL and HASH
    share one table. HASH and an evaluating DCHECK share q, charged before
    the bit. DCHECK fills every missing input of the selected finite node
    slice, retaining assigned values, before testing second-preimage
    existence over the whole function. The fill is internal to one check. *)

Module dspr_rom.
Definition map_id : nat := 4400.
Definition count_id : nat := 4401.
Definition HASH : nat := 4402.

Section Game.
Context (T : thf) (encode : dspr.node -> th_M T)
  (C : th_T T -> bool) (p q : nat).

Definition hash_input := (th_PP T × th_T T) × th_M T.
Definition map_loc := rom_map_loc hash_input (th_N T) map_id.
Definition count_loc := rom_count_loc count_id.
Definition locations := unionm (dspr.locations T) [fmap map_loc; count_loc].
Definition read_hash := rom_read hash_input (th_N T) map_id (th_dN T).
Definition charge := rom_charge count_id q.

Definition slice_keys (pp : th_PP T) (t : th_T T) : {fset hash_input} :=
  fset [seq ((pp,t),encode z) | z <- enum dspr.finite_node].
Definition missing_keys pp t (tab : chMap hash_input (th_N T)) :=
  [seq z <- slice_keys pp t | z \notin domm tab].
Definition complete_slice pp t : raw_code 'unit :=
  tab ← get map_loc ;;
  tab' ← fill_code (th_dN T) (missing_keys pp t tab) tab ;;
  #put map_loc := tab' ;;
  ret tt.
Definition table_second_preimage (tab : chMap hash_input (th_N T)) pp t (x : dspr.node) :=
  @dspr.second_preimage dspr.finite_node _
    (fun z => getm tab ((pp,t),encode z)) x.
Definition has_second_preimage pp t x : raw_code 'bool :=
  complete_slice pp t ;;
  tab ← get map_loc ;;
  ret (table_second_preimage tab pp t x).

#[export] Instance read_hash_valid (I : Interface) x : ValidCode locations I (read_hash x).
Proof. rewrite /read_hash /rom_read /locations /map_loc; ssprove_valid. Qed.
#[export] Instance seed_valid (I : Interface) : ValidCode locations I (dspr.get_pp T).
Proof. rewrite /dspr.get_pp /locations /dspr.locations; ssprove_valid. Qed.
#[export] Instance charge_valid (I : Interface) : ValidCode locations I charge.
Proof. rewrite /charge /rom_charge /locations /count_loc; ssprove_valid. Qed.
#[export] Instance complete_valid (I : Interface) pp t :
  ValidCode locations I (complete_slice pp t).
Proof.
rewrite /complete_slice /locations; ssprove_valid.
exact: fill_code_valid.
Qed.
#[export] Instance second_preimage_valid (I : Interface) pp t x :
  ValidCode locations I (has_second_preimage pp t x).
Proof.
rewrite /has_second_preimage.
eapply valid_bind; first exact: complete_valid.
move=> []; rewrite /locations; ssprove_valid.
Qed.

Definition check_body (b : bool) (candidate : nat * bool) : raw_code 'bool :=
  done ← get dspr.done_loc ;; #assert ~~ done ;;
  revealed ← get dspr.revealed_loc ;; #assert revealed ;;
  pp ← getSome (dspr.pp_loc T) ;;
  targets ← get (dspr.targets_loc T) ;;
  #put dspr.done_loc := true ;;
  match getm targets candidate.1 with
  | None => ret false
  | Some (t,x) =>
      charge ;;
      sp ← has_second_preimage pp t x ;;
      ret (if b then sp == candidate.2 else sp)
  end.

#[export] Instance check_valid (I : Interface) b candidate :
  ValidCode locations I (check_body b candidate).
Proof.
rewrite /check_body /locations /dspr.locations; ssprove_valid.
all: first [exact: charge_valid | exact: second_preimage_valid].
Qed.

Definition I_DSPR_prefix := [interface
  [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T };
  [ dspr.DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T }
].
Definition I_DSPR := [interface
  [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T };
  [ dspr.DGETPP ] : { 'unit ~> th_PP T };
  [ EVAL ] : { th_T T × th_M T ~> th_N T };
  [ HASH ] : { hash_input ~> th_N T };
  [ dspr.DCHECK ] : { 'nat × 'bool ~> 'bool }
].

(* Explicit validity avoids typeclass search through the finite slice
   completion and dependent target-lookup branches. *)
Definition DSPR_rom (b : bool) : game I_DSPR.
Proof.
notypeclasses refine [package locations;
  [ dspr.DQUERY ] : { th_T T × dspr.node ~> th_N T } '(t,x) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    #assert C t ;;
    revealed ← get dspr.revealed_loc ;; #assert ~~ revealed ;;
    tweaks ← get (dspr.tweaks_loc T) ;;
    #assert (size tweaks < p)%nat ;; #assert t \notin tweaks ;;
    targets ← get (dspr.targets_loc T) ;;
    #put (dspr.targets_loc T) := setm targets (size tweaks) (t,x) ;;
    #put (dspr.tweaks_loc T) := rcons tweaks t ;;
    pp ← dspr.get_pp T ;;
    read_hash ((pp,t),encode x)
  };
  [ dspr.DGETPP ] : { 'unit ~> th_PP T } (_) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    pp ← dspr.get_pp T ;; #put dspr.revealed_loc := true ;; ret pp
  };
  [ EVAL ] : { th_T T × th_M T ~> th_N T } '(t,m) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    #assert ~~ C t ;;
    pp ← dspr.get_pp T ;; read_hash ((pp,t),m)
  };
  [ HASH ] : { hash_input ~> th_N T } (z) {
    done ← get dspr.done_loc ;; #assert ~~ done ;;
    charge ;; read_hash z
  };
  [ dspr.DCHECK ] : { 'nat × 'bool ~> 'bool } (candidate) {
    check_body b candidate
  }
].
ssprove_valid.
all: first [exact: seed_valid | exact: read_hash_valid | exact: charge_valid | exact: check_valid | rewrite /locations /dspr.locations; fmap_solve].
Defined.

(* Refine first so interface injection is discharged explicitly. *)
Definition measure (B : package I_DSPR_prefix dspr.candidate_export) : package I_DSPR A_export.
Proof.
notypeclasses refine [package (loc B);
  [ RUN.1 ] : { 'unit ~> 'bool } (_) {
    candidate ← resolve B (mkopsig dspr.DRUN 'unit ('nat × 'bool)) tt ;;
    opr (mkopsig dspr.DCHECK ('nat × 'bool) 'bool) candidate (fun b => ret b)
  }
].
ssprove_valid.
eapply valid_injectMap; last eapply valid_resolve; try exact: pack_valid.
- rewrite /I_DSPR /I_DSPR_prefix; fmap_solve.
- by fmap_solve.
Defined.

End Game.

Definition AdvOf {T : thf} (G : bool -> nom_package)
    (B : package (I_DSPR_prefix T) dspr.candidate_export) : Axioms.R :=
  dspr.success_gap G (measure T B).

End dspr_rom.
