(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.itsr_erasure

    Erase the origin, full-output slot and first-pull records from the lazy
    trace model. The public ITSR observations are unchanged. *)

From Shrincs.internal.ssprove.lib Require Import prelude games.defer.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  oracle itsr itsr_trace heap_erasure completion completed_invariant.
From mathcomp Require Import reals distr realsum.

Import PackageNotation games.itsr itsr_rom itsr_trace.
#[local] Open Scope package_scope.

Module itsr_erasure.
Section Erasure.
Context (F : khf) (E : ordType) (parse : kh_M F -> kh_N F -> {fset E}).

Definition ghost_ids := [:: 4510; 4511; 4512; 4513; 4514]%nat.
Definition erase := erase_heap ghost_ids.

Lemma erase_get h (l : Location) : l.1 \notin ghost_ids ->
  get_heap (erase h) l = get_heap h l.
Proof. exact: erase_heap_get. Qed.

Lemma erase_put h (l : Location) (v : l) : l.1 \notin ghost_ids ->
  erase (set_heap h l v) = set_heap (erase h) l v.
Proof. exact: erase_heap_put. Qed.

Lemma erase_hidden h (l : Location) (v : l) : l.1 \in ghost_ids ->
  erase (set_heap h l v) = erase h.
Proof. exact: erase_heap_hidden. Qed.

Lemma erase_dist {A : choice_type} (d : dist A) h :
  completed_run d (erase h) = dmargin (tw_pair erase) (completed_run d h).
Proof.
apply: (erase_heap_frame ghost_ids emptym).
by move=> l /fhas_empty.
Qed.

Lemma erase_read_value s x h :
  completed_run (itsr_rom.read_hash F x) (erase h) =
  dmargin (tw_pair erase) (completed_run (read_value F false s x) h).
Proof.
rewrite /itsr_rom.read_hash /rom_read /read_value.
cbn [completed_run].
rewrite erase_get //.
case: (getm (get_heap h (map_loc F)) x) => [y|].
- by rewrite /= dmarginE dlet_unit_ext.
- apply: completed_transport_bind; first exact: erase_dist.
  move=> y h'.
  cbn [completed_run].
  rewrite dmarginE dlet_unit_ext /tw_pair /=.
  by rewrite erase_put // erase_hidden.
Qed.

Lemma erase_register_prefix {A : choiceType} s x (c : raw_code A)
    (k : slot -> raw_code A) h :
  (forall old h', completed_run c (erase h') =
    dmargin (tw_pair erase) (completed_run (k old) h')) ->
  completed_run c (erase h) =
  dmargin (tw_pair erase) (completed_run (bind (register F s x) k) h).
Proof.
move=> hk.
rewrite /register; cbn [bind completed_run].
case ho : (getm (get_heap h (origins_loc F)) x) => [old|]; first exact: hk.
cbn [bind completed_run].
by rewrite -(erase_hidden h (origins_loc F)
  (setm (get_heap h (origins_loc F)) x s)).
Qed.

Lemma erase_pull_prefix {A : choiceType} j s (c c' : raw_code A) h :
  (forall h', completed_run c (erase h') =
    dmargin (tw_pair erase) (completed_run c' h')) ->
  completed_run c (erase h) =
  dmargin (tw_pair erase) (completed_run (record_pull j s ;; c') h).
Proof.
move=> hk.
rewrite /record_pull; case: s => [b i] /=.
case: b; cbn [bind completed_run]; first exact: hk.
case: (getm (get_heap h pulls_loc) i); cbn [bind completed_run];
  first by move=> n; exact: hk.
by rewrite -(erase_hidden h pulls_loc (setm (get_heap h pulls_loc) i j)).
Qed.

Lemma erase_read s x h :
  completed_run (itsr_rom.read_hash F x) (erase h) =
  dmargin (tw_pair erase) (completed_run (itsr_trace.read_hash F false s x) h).
Proof.
rewrite /itsr_trace.read_hash.
apply: erase_register_prefix => old h'.
exact: erase_read_value.
Qed.

Lemma erase_entries log h :
  completed_run (itsr_rom.read_entries F E parse log) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (itsr_trace.read_entries F E parse false log) h).
Proof.
elim: log h => [|x log ih] h.
- by rewrite /= dmarginE dlet_unit_ext.
- cbn [itsr_rom.read_entries itsr_trace.read_entries].
  apply: completed_transport_bind; first exact: erase_read.
  move=> y h'.
  apply: completed_transport_bind; first exact: ih.
  by move=> entries h''; rewrite /= dmarginE dlet_unit_ext.
Qed.

Lemma erase_charge q h :
  completed_run (rom_charge count_id q) (erase h) =
  dmargin (tw_pair erase) (completed_run (rom_charge count_id q) h).
Proof.
apply: (erase_heap_frame ghost_ids [fmap count_loc]).
by move=> l hl; fmap_invert hl.
Qed.

Lemma erase_oracle p q b (o : opsig) (x : src o) h :
  fhas (I_ITSR_rom F) o ->
  completed_run (resolve (ITSR_rom F E parse p q b) o x) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (resolve (trace_game F E parse false p q b) o x) h).
Proof.
move=> ho; fmap_invert ho.
- Timeout 60 (rewrite /ITSR_rom /trace_game /resolve /= !coerce_kleisliE).
  cbn [completed_run].
  rewrite erase_get // !completed_assert.
  case: (~~ get_heap h itsr_done_loc); last by rewrite dmarginE dlet_unit_ext.
  cbn [completed_run].
  rewrite erase_get // !completed_assert.
  case: (get_heap h itsr_count_loc < p)%nat;
    last by rewrite dmarginE dlet_unit_ext.
  cbn [completed_run].
  rewrite -erase_put //.
  apply: completed_transport_bind; first exact: erase_dist.
  move=> k s.
  apply: erase_register_prefix => old s'.
  apply: erase_pull_prefix => s''.
  cbn [completed_run].
  rewrite erase_get // dmarginE dlet_unit_ext /tw_pair /=.
  by rewrite erase_put.
- Timeout 60 (rewrite /ITSR_rom /trace_game /resolve /= !coerce_kleisliE).
  cbn [completed_run].
  rewrite erase_get // !completed_assert.
  case: (~~ get_heap h itsr_done_loc); last by rewrite dmarginE dlet_unit_ext.
  cbn [completed_run].
  rewrite !get_set_heap_neq //.
  rewrite erase_get // erase_get //.
  rewrite -(erase_put h itsr_done_loc true) //.
  rewrite -(erase_hidden (set_heap h itsr_done_loc true)
    (candidate_loc F) (Some x)) //.
  apply: completed_transport_bind.
  + apply: (erase_heap_frame ghost_ids [fmap count_loc]).
    * by move=> l hl; fmap_invert hl.
    * ssprove_valid.
  + move=> u s.
    apply: completed_transport_bind; first exact: erase_read.
    move=> y s'.
    apply: completed_transport_bind; first exact: erase_entries.
    move=> entries s''.
    cbn [completed_run].
    rewrite dmarginE dlet_unit_ext /tw_pair /= erase_hidden //.
    by rewrite andbA.
- Timeout 60 (rewrite /ITSR_rom /trace_game /resolve /= !coerce_kleisliE).
  cbn [completed_run].
  rewrite erase_get // !completed_assert.
  case: (~~ get_heap h itsr_done_loc); last by rewrite dmarginE dlet_unit_ext.
  cbn [completed_run].
  rewrite erase_get //.
  apply: completed_transport_bind.
  + apply: (erase_heap_frame ghost_ids [fmap count_loc]).
    * by move=> l hl; fmap_invert hl.
    * ssprove_valid.
  + move=> u s; exact: erase_read.
Qed.

Lemma erase_adaptive p q b (L : Locations)
    (sepL : fseparate L (itsr_trace.locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_ITSR_rom F) c) h :
  completed_run (code_link c (ITSR_rom F E parse p q b)) (erase h) =
  dmargin (tw_pair erase)
    (completed_run (code_link c (trace_game F E parse false p q b)) h).
Proof.
have hn l : fhas L l -> l.1 \notin ghost_ids.
{ move=> hl; have hs := notin_has_separate _ _ _ hl sepL.
  move: hs; rewrite /itsr_trace.locations domm_union in_fsetU negb_or
    => /andP [_ hs].
  by move: hs; rewrite /ghost_locations domm_mkfmap /ghost_ids !inE. }
eapply completed_transport_link with (L := L) (I := I_ITSR_rom F).
- move=> s l hl; exact: erase_get (hn l hl).
- move=> s l v hl; exact: erase_put (hn l hl).
- move=> o x ho s; exact: erase_oracle.
- exact: vc.
Qed.

Lemma erase_event p q b (L : Locations)
    (sepL : fseparate L (itsr_trace.locations F))
    {A : choiceType} (c : raw_code A) (vc : ValidCode L (I_ITSR_rom F) c)
    h (P : pred A) :
  \P_[Pr_code (code_link c (ITSR_rom F E parse p q b)) (erase h)]
    [pred out | P out.1] =
  \P_[Pr_code (code_link c (trace_game F E parse false p q b)) h]
    [pred out | P out.1].
Proof.
rewrite -[LHS]completed_run_event -[RHS]completed_run_event.
rewrite (erase_adaptive p q b L sepL c vc h) pr_dmargin.
apply: eq_pr => -[[a|] s]; by [].
Qed.

End Erasure.
End itsr_erasure.
