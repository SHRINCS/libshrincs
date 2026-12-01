(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.dspr_state

    A reserved class slice contains at most one target entry plus the
    number of charged HASH calls. Every target remains in the lazy table. *)

From Shrincs.internal.ssprove.lib Require Import prelude toolkit.probability toolkit.reprogram_sep.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import oracle dspr dspr_fill smud_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation dspr_rom GRing.Theory Num.Theory Order.POrderTheory.
#[local] Open Scope package_scope.
#[local] Open Scope ring_scope.

Section State.
Context (T : thf) (encode : dspr.node -> th_M T) (C : th_T T -> bool)
  (N : nat) (enc : 'I_N -> th_N T).

Definition dspr_load (pp : th_PP T) (t : th_T T)
    (tab : chMap (hash_input T) (th_N T)) :=
  count (fun z => z.1 == (pp,t)) (domm tab).
Definition dspr_images (tab : chMap (hash_input T) (th_N T)) :=
  forall z y, getm tab z = Some y -> exists i, y = enc i.

Record dspr_state (h : heap) : Prop := {
  dspr_state_load : forall pp t, C t ->
    (dspr_load pp t (get_heap h (map_loc T)) <=
      get_heap h count_loc + (t \in get_heap h (dspr.tweaks_loc T)))%nat;
  dspr_state_images : dspr_images (get_heap h (map_loc T));
  dspr_state_targets : forall j t x,
    getm (get_heap h (dspr.targets_loc T)) j = Some (t,x) ->
    C t /\ exists pp i,
      get_heap h (dspr.pp_loc T) = Some pp /\
      getm (get_heap h (map_loc T)) ((pp,t),encode x) = Some (enc i)
}.

Lemma dspr_state_empty : dspr_state empty_heap.
Proof.
split.
- by move=> pp t ht; rewrite /dspr_load domm0.
- by move=> z y; rewrite emptymE.
- by move=> j t x; rewrite emptymE.
Qed.

Lemma dspr_load_set pp t tab z y :
  (dspr_load pp t (setm tab z y) <= (z.1 == (pp,t)) + dspr_load pp t tab)%nat.
Proof.
rewrite /dspr_load domm_set count_fsetU1.
apply: leq_add => //.
by case: (z \notin domm tab); case: (z.1 == (pp,t)).
Qed.

Lemma dspr_images_set tab z y :
  dspr_images tab -> (exists i, y = enc i) -> dspr_images (setm tab z y).
Proof.
move=> hi hy k v; rewrite setmE.
case: (k == z); first by move=> [<-].
exact: hi.
Qed.

Lemma dspr_state_frame h h' :
  get_heap h' (map_loc T) = get_heap h (map_loc T) ->
  get_heap h' count_loc = get_heap h count_loc ->
  get_heap h' (dspr.tweaks_loc T) = get_heap h (dspr.tweaks_loc T) ->
  get_heap h' (dspr.targets_loc T) = get_heap h (dspr.targets_loc T) ->
  get_heap h' (dspr.pp_loc T) = get_heap h (dspr.pp_loc T) ->
  dspr_state h -> dspr_state h'.
Proof.
move=> hm hn hw ht hp [hl hi hk]; split.
- by rewrite hm hn hw.
- by rewrite hm.
- by rewrite ht hp hm.
Qed.

Lemma dspr_state_put h (l : Location) (v : l) :
  l.1 != (map_loc T).1 -> l.1 != count_loc.1 ->
  l.1 != (dspr.tweaks_loc T).1 -> l.1 != (dspr.targets_loc T).1 ->
  l.1 != (dspr.pp_loc T).1 -> dspr_state h -> dspr_state (set_heap h l v).
Proof.
move=> hm hn hw ht hp hs.
apply: (dspr_state_frame h) => //; by rewrite get_set_heap_neq // eq_sym.
Qed.

Lemma dspr_seed_support h out :
  out \in dinsupp (Pr_code (dspr.get_pp T) h) ->
  get_heap out.2 (dspr.pp_loc T) = Some out.1 /\
  (get_heap h (dspr.pp_loc T) = None \/ get_heap h (dspr.pp_loc T) = Some out.1) /\
  (forall l : Location, l.1 != (dspr.pp_loc T).1 -> get_heap out.2 l = get_heap h l).
Proof.
rewrite /dspr.get_pp Pr_code_get.
case hp: (get_heap h (dspr.pp_loc T)) => [pp|].
- rewrite Pr_code_ret => /in_dunit -> /=.
  split=> //; split; first by right.
  by move=> l hl.
- move=> /stateless_support [pp].
  rewrite Pr_code_put Pr_code_ret => /in_dunit -> /=.
  split; first by rewrite get_set_heap_eq.
  split; first by left.
  by move=> l hl; rewrite get_set_heap_neq.
Qed.

Lemma dspr_seed_state : preserves_state dspr_state (dspr.get_pp T).
Proof.
move=> h [hl hi hk] out ho.
case: (dspr_seed_support h out ho) => hp [hpold hf].
split.
- move=> pp t ht; rewrite !hf //; exact: hl pp t ht.
- by rewrite hf.
- move=> j t x; rewrite hf // => hx.
  case: (hk j t x hx) => hc [pp [i [hpo hmap]]].
  split=> //; exists pp, i; split.
  + case: hpold => he; first by rewrite he in hpo.
    by move: hpo; rewrite he => [[<-]].
  + by rewrite hf.
Qed.

Record dspr_read_result (h : heap) (z : hash_input T) (out : th_N T * heap) : Prop := {
  dspr_read_frame : forall l : Location,
    l.1 != (map_loc T).1 -> get_heap out.2 l = get_heap h l;
  dspr_read_value : getm (get_heap out.2 (map_loc T)) z = Some out.1;
  dspr_read_extends : forall k y, getm (get_heap h (map_loc T)) k = Some y ->
    getm (get_heap out.2 (map_loc T)) k = Some y;
  dspr_read_load : forall pp t,
    (dspr_load pp t (get_heap out.2 (map_loc T)) <=
      (z.1 == (pp,t)) + dspr_load pp t (get_heap h (map_loc T)))%nat;
  dspr_read_images : dspr_images (get_heap out.2 (map_loc T))
}.

Context (hu : Pr_fst (th_dN T) = dmargin enc (uniform N).π2).

Lemma dspr_sample_image y : y \in dinsupp (Pr_fst (th_dN T)) -> exists i, y = enc i.
Proof.
rewrite hu dmarginE => /dinsupp_dlet [i hi hy].
exists i; move: hy; rewrite -in_dinsupp => /in_dunit ->.
reflexivity.
Qed.

Lemma dspr_read_support h z out :
  dspr_images (get_heap h (map_loc T)) ->
  out \in dinsupp (Pr_code (read_hash T z) h) -> dspr_read_result h z out.
Proof.
move=> hi; rewrite /read_hash /rom_read Pr_code_get.
case hz: (getm (get_heap h (map_loc T)) z) => [y|].
- rewrite Pr_code_ret => /in_dunit -> /=.
  split=> //.
  by move=> pp t; rewrite leq_addl.
- rewrite (Pr_code_fst (prog_valid (th_dN T))) => /dinsupp_dlet [y hy ho].
  move: ho; rewrite -in_dinsupp Pr_code_put Pr_code_ret => /in_dunit -> /=.
  split.
  + by move=> l hl; rewrite get_set_heap_neq.
  + by rewrite get_set_heap_eq setmE eqxx.
  + move=> k v hk; rewrite get_set_heap_eq setmE.
    case hkez: (k == z); last exact: hk.
    by move/eqP: hkez=>he; subst k; rewrite hz in hk.
  + move=> pp t; rewrite get_set_heap_eq; exact: dspr_load_set.
  + rewrite get_set_heap_eq; apply: dspr_images_set hi _.
    exact: dspr_sample_image.
Qed.

Lemma dspr_state_read h z out :
  dspr_state h -> dspr_read_result h z out ->
  (forall pp t, C t ->
    ((z.1 == (pp,t)) + dspr_load pp t (get_heap h (map_loc T)) <=
      get_heap h count_loc + (t \in get_heap h (dspr.tweaks_loc T)))%nat) ->
  dspr_state out.2.
Proof.
move=> [hl hi hk] [hf hv he hb hy] hb'; split.
- move=> pp t ht; rewrite (hf count_loc erefl) (hf (dspr.tweaks_loc T) erefl).
  exact: leq_trans (hb pp t) (hb' pp t ht).
- exact: hy.
- move=> j t x; rewrite hf // => hx.
  case: (hk j t x hx) => hc [pp [i [hp hm]]].
  split=> //; exists pp, i; split.
  + by rewrite hf.
  + exact: he _ _ hm.
Qed.

Definition dspr_record h t x :=
  set_heap (set_heap h (dspr.targets_loc T)
    (setm (get_heap h (dspr.targets_loc T))
      (size (get_heap h (dspr.tweaks_loc T))) (t,x)))
    (dspr.tweaks_loc T) (rcons (get_heap h (dspr.tweaks_loc T)) t).

Lemma dspr_query_finish h t x seedout out :
  dspr_state h -> C t -> t \notin get_heap h (dspr.tweaks_loc T) ->
  seedout \in dinsupp (Pr_code (dspr.get_pp T) (dspr_record h t x)) ->
  out \in dinsupp (Pr_code (read_hash T ((seedout.1,t),encode x)) seedout.2) ->
  dspr_state out.2.
Proof.
move=> [hl hi hk] hc ht hs hr.
case: (dspr_seed_support _ _ hs) => hp [hpold hf].
have hm : get_heap seedout.2 (map_loc T) = get_heap h (map_loc T).
{ by rewrite hf // /dspr_record !get_set_heap_neq. }
have hi' : dspr_images (get_heap seedout.2 (map_loc T)) by rewrite hm.
case: (dspr_read_support _ _ _ hi' hr) => gf gv ge gb gi.
have frame l : l.1 != (map_loc T).1 -> l.1 != (dspr.pp_loc T).1 ->
    get_heap out.2 l = get_heap (dspr_record h t x) l.
{ by move=> lm lp; rewrite gf // hf. }
split.
- move=> pp' t' hc'.
  rewrite (frame count_loc erefl erefl) (frame (dspr.tweaks_loc T) erefl erefl)
    /dspr_record get_set_heap_eq !get_set_heap_neq //.
  have hb := gb pp' t'; rewrite hm in hb.
  apply: leq_trans hb _.
  have hold := hl pp' t' hc'.
  case heq: (t' == t).
  + move/eqP: heq => heq; subst t'.
    move: hold; rewrite (negbTE ht) addn0 => hold.
    rewrite mem_rcons inE eqxx /= addn1.
    apply: leq_trans (leq_add (leq_b1 _) hold) _.
    by rewrite add1n.
  + rewrite mem_rcons inE heq /=.
    have he : (seedout.1,t) != (pp',t').
    { by rewrite xpair_eqE andbC eq_sym heq. }
    by rewrite (negbTE he) add0n.
- exact: gi.
- move=> j t' x'; rewrite frame // /dspr_record get_set_heap_neq //
    get_set_heap_eq setmE.
  case hj: (j == size (get_heap h (dspr.tweaks_loc T))).
  + move=> [<- <-]; split=> //.
    case: (gi _ _ gv) => i hy.
    exists seedout.1, i; split; first by rewrite gf.
    by rewrite -hy.
  + move=> hx.
    case: (hk j t' x' hx) => hc' [pp [i [hpo hmap]]].
    split=> //; exists pp, i; split.
    * rewrite gf //.
      move: hpold; rewrite /dspr_record !get_set_heap_neq // hpo.
      case=> he; first discriminate.
      by case: he => he; rewrite -he in hp.
    * apply: ge; by rewrite hm.
Qed.

End State.
