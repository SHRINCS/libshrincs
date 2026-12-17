(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)


(** * Shrincs.internal.ssprove.suf.sl.path

    Merkle path binding for both FORS and XMSS. Even if the recovered
    leaf is honest, changed authentication bytes give different ordered
    inputs at a node on the verified path. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.relational_rules.
From Shrincs Require Import spec games schemes.
From Shrincs.internal.ssprove.slh Require Import games sampling.filter
  fors.cover_ideal fors.cover_hop.
From mathcomp Require Import word_ssrZ word reals.
From mathcomp.experimental_reals Require Import distr realsum.
From SSProve.Crypt Require Import jasmin_word jasmin_wsize.
From Shrincs.internal.ssprove.lib Require Import chain.core.
From Shrincs.internal.ssprove Require Import hash shape.
From Shrincs.internal.ssprove.slh Require Import params instance model.address
  model.wots model.merkle model.xmss model.fors model.hypertree model.signature
  bridge.digest bridge.digits bridge.model bridge.table bridge.verify
  wots.classes wots.schedule wots.universe wots.chain_hop wots.pk_hop
  hypertree.layer hypertree.classify hypertree.forgery hypertree.merkle_extract
  fors.parse fors.nodes fors.classes fors.roots fors.leaf_hop fors.universe
  fors.roots_hop fors.tree fors.tree_hop fors.tree_wit fors.tree_hop_ok
  fors.tree_mem fors.accept_honest sampling.hop sampling.th_form
  sampling.tcr_service sampling.kprog.
From Shrincs.internal.ssprove.suf.sl Require Import binding.

Import PackageNotation GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope nat_scope.
#[local] Open Scope package_scope.
#[local] Open Scope sep_scope.

Section Path.
Context (pk : slh_public_key) (leaf : nat -> bytes 16)
  (addr : nat -> nat -> shrincs_slh_address)
  (index : nat) (auth : seq (bytes 16)) (fl : bytes 16).

Definition slh_path_hash h i (l r : bytes 16) :=
  shrincs_slh_sha256_hash pk.1 (addr h i) [:: l; r].

Let node := shrincs_slh_node leaf slh_path_hash.
Let path := shrincs_slh_path_value slh_path_hash index auth fl.

Definition slh_path_compare (j : nat) : slh_comparison :=
  let p := index %/ 2 ^ j.+1 in
  (addr j.+1 p,
   (if odd (index %/ 2 ^ j) then [:: nth fl auth j; path j]
    else [:: path j; nth fl auth j]),
   [:: node j p.*2; node j p.*2.+1]).

Lemma slh_path_parent j :
  let i := index %/ 2 ^ j in
  let p := index %/ 2 ^ j.+1 in
  (if odd i then [:: node j (shrincs_slh_sibling i); node j i]
   else [:: node j i; node j (shrincs_slh_sibling i)]) =
  [:: node j p.*2; node j p.*2.+1].
Proof.
  have h := f_equal (fun p => [:: p.1; p.2])
    (merkle_inputs_node leaf slh_path_hash j index).
  rewrite /merkle_inputs in h.
  by cbv zeta; case: (odd _) h.
Qed.

Context (height : nat) (targets : seq tcr_call) (calls : seq slh_comparison).

Lemma slh_path_bound :
  size auth = height ->
  slh_binding_wit pk targets calls = None ->
  (forall j, j < height -> slh_path_compare j \in calls) ->
  (forall j, j < height ->
    let p := index %/ 2 ^ j.+1 in
    slh_hash_tag (addr j.+1 p) /\
    hcall_trace (addr j.+1 p) [:: node j p.*2; node j p.*2.+1] \in targets /\
    forall l r l' r' : bytes 16,
      slh_th_message (addr j.+1 p) [:: l; r] =
      slh_th_message (addr j.+1 p) [:: l'; r'] -> l=l' /\ r=r') ->
  path height = node height (index %/ 2 ^ height) ->
  fl = leaf index /\ auth = shrincs_slh_auth leaf slh_path_hash height index.
Proof.
  move=> hsize hn hc ht hroot.
  have hstep : forall j, j < height ->
      path j.+1 = node j.+1 (index %/ 2 ^ j.+1) ->
      path j = node j (index %/ 2 ^ j) /\
      nth fl auth j = node j (shrincs_slh_sibling (index %/ 2 ^ j)).
  { move=> j hj h.
    have [htag [hmem hinj]] := ht j hj.
    have hcall := hc j hj.
    rewrite /slh_path_compare in hcall.
    have he := slh_binding_none _ _ _ _ _ _ hn hcall htag hmem.
    rewrite /path shrincs_slh_path_valueS /shrincs_slh_merkle_step in h.
    have heq : shrincs_slh_sha256_hash pk.1 (addr j.+1 (index %/ 2 ^ j.+1))
        (if odd (index %/ 2 ^ j) then [:: nth fl auth j; path j]
         else [:: path j; nth fl auth j]) =
        node j.+1 (index %/ 2 ^ j.+1).
    { by case: (odd _) h. }
    specialize (he heq).
    rewrite -(slh_path_parent j) in he.
    case: (odd _) he => he.
    - by case: (hinj _ _ _ _ he) => h0 h1.
    - exact: hinj he. }
  have hall : forall k, k <= height -> path k = node k (index %/ 2 ^ k) ->
      fl = leaf index /\ forall j, j < k ->
        nth fl auth j = node j (shrincs_slh_sibling (index %/ 2 ^ j)).
  { elim=> [|k ih] hk he.
    - by rewrite expn0 divn1 in he.
    - have [hp ha] := hstep k hk he.
      have [hl hs] := ih (ltnW hk) hp.
      split => // j hj.
      case: (ltnP j k) => hjk; first exact: hs.
      have -> : j = k by apply/eqP; rewrite eqn_leq hjk andbT.
      exact ha. }
  have [hl hs] := hall height (leqnn height) hroot.
  split => //.
  apply: (@eq_from_nth _ fl); first by rewrite hsize shrincs_slh_auth_length.
  move=> j. rewrite hsize => hj.
  by rewrite shrincs_slh_auth_nth // hs.
Qed.

End Path.
