(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.suf.grind.experiment

    The sole change to [stcrp_option.STCRP_option_game] and its ROM
    counterpart is that SCHECK replaces [m != m0] with [candidate != target].
    A second counter on the same digest can win only if its encoded hash
    input differs. Counters with the same two bytes alias in FXMSS. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs Require Import games.

Import PackageNotation stcrp_option.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Module stcrp_option_strong.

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

Module stcrp_option_strong_rom.

Import stcrp_option_rom.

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
