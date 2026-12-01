(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 *)

(** * Shrincs.internal.ssprove.rom.tcrx_initial

    The orbit translation stores the backend's defaults explicitly. These
    writes are observationally equal to the empty heap on valid locations. *)

From Shrincs.internal.ssprove.lib Require Import prelude.
From Shrincs.internal.ssprove.lib.toolkit Require Import heap_observe.
From Shrincs Require Import games.
From Shrincs.internal.ssprove.rom Require Import
  smtcr smtcr_shadow tcrx tcrx_orbit tcrx_table tcrx_transfer
  tcrx_frame tcrx_reduction heap_erasure.
From mathcomp Require Import reals distr realsum.

Import PackageNotation.
#[local] Open Scope package_scope.

Lemma observe_default_put L h (l : Location) :
  fhas L l -> heap_observe L h empty_heap ->
  heap_observe L (set_heap h l (heap_init l)) empty_heap.
Proof.
move=> hl he l' hl'.
case: (eqVneq l'.1 l.1) => hn.
- have -> := heap_location_unique L l' l hl' hl hn.
  by rewrite get_set_heap_eq get_empty_heap.
- rewrite get_set_heap_neq //; exact: he.
Qed.

Section Initial.
Context (T : thf) (partner : th_T T -> th_T T).

Lemma transfer_empty_observe (L : Locations) :
  fsubmap (smtcr_rom.locations (orbit_thf T)) L ->
  heap_observe L (transfer T partner empty_heap) empty_heap.
Proof.
move=> hs.
have hl l : fhas (smtcr_rom.locations (orbit_thf T)) l -> fhas L l.
{ exact: fsubmap_fhas hs. }
rewrite /transfer !get_empty_heap erase_heap_empty encode_table_empty.
do 6 (apply: observe_default_put; first (apply: hl; rewrite /smtcr_rom.locations; fmap_solve)).
by move=> l _.
Qed.

End Initial.

Section Locations.
Context (T : thf).

Definition extra_locations :=
  unionm (tcrx_rom.locations T) (smtcr_shadow.locations (orbit_thf T)).

Lemma extra_reduction_sub : fsubmap (reduction_locations T) extra_locations.
Proof.
apply: fsubmapUl_trans.
rewrite /reduction_locations /tcrx_rom.locations; fmap_solve.
Qed.

Lemma extra_shadow_sub :
  fsubmap (smtcr_shadow.locations (orbit_thf T)) extra_locations.
Proof.
apply: fsubmapUr.
apply: fseparate_compat.
rewrite /tcrx_rom.locations /smtcr_shadow.locations; fmap_solve.
Qed.

Lemma backend_shadow_sub :
  fsubmap (smtcr_rom.locations (orbit_thf T))
    (smtcr_shadow.locations (orbit_thf T)).
Proof. rewrite /smtcr_rom.locations /smtcr_shadow.locations; fmap_solve. Qed.

Lemma reduction_shadow_sep :
  fseparate (reduction_locations T) (smtcr_shadow.locations (orbit_thf T)).
Proof. rewrite /reduction_locations /smtcr_shadow.locations; fmap_solve. Qed.

Lemma extra_private L : fseparate L extra_locations ->
  forall l : Location, fhas L l -> l.1 \notin transfer_private_ids.
Proof.
move=> hs l hl.
have hn := notin_has_separate _ _ _ hl hs.
have hid : forall k, k \in transfer_private_ids -> k \in domm extra_locations.
{ move=> k hk.
  rewrite /extra_locations domm_union /tcrx_rom.locations
    /smtcr_shadow.locations !domm_set domm0 !in_fsetU !in_fset1 !in_fset0.
  move: hk.
  rewrite /transfer_private_ids /transfer_ids !mem_cat !in_cons in_nil.
  change ([|| [|| k == 44, k == 45, k == 46, k == 47, k == 4100,
    k == 4101, k == 1010, k == 4300, k == 4301 | false],
    k == 1011, k == 1012, k == 1013 | false] ->
    [|| [|| k == 1010, k == 1011, k == 1012, k == 1013, k == 4300,
    k == 4301 | false], k == 44, k == 45, k == 46, k == 47, k == 4100,
    k == 4101, k == 4103, k == 4104, k == 4105, k == 4106 | false]).
  clear - k.
  rewrite /is_true !Bool.orb_true_iff.
  tauto. }
apply/negP => hk.
by move: hn; rewrite (hid _ hk).
Qed.

Lemma valid_reduction_link C partner p L {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (tcrx_rom.I_TCRX_rom T) c) :
  fseparate L (reduction_locations T) ->
  ValidCode (unionm L (reduction_locations T)) (smtcr_rom.I_SMTCR_rom (orbit_thf T))
    (code_link c (R_tcrx T C partner p)).
Proof.
move=> hs.
have h1 := valid_injectLocations _ _ _ _ (fsubmapUl L (reduction_locations T)) vc.
have h2 := valid_package_inject_locations _ _ _ _ _
  (fsubmapUr _ _ (fseparate_compat _ _ hs)) (pack_valid (R_tcrx T C partner p)).
exact: valid_code_link _ _ _ _ _ _ h1 h2.
Qed.

Lemma backend_initial C partner p q b L {A : choiceType} (c : raw_code A)
    (vc : ValidCode L (smtcr_rom.I_SMTCR_rom (orbit_thf T)) c) :
  fseparate L (smtcr_shadow.locations (orbit_thf T)) ->
  dfst (Pr_code (code_link c (smtcr_rom.SMTCR_rom (orbit_thf T) C p q b))
    (transfer T partner empty_heap)) =
  dfst (Pr_code (code_link c (smtcr_rom.SMTCR_rom (orbit_thf T) C p q b))
    empty_heap).
Proof.
move=> hs.
have hu := fsubmapUr_trans _ _ _ (fseparate_compat _ _ hs) backend_shadow_sub.
have hv := valid_injectLocations _ _ _ _
  (fsubmapUl L (smtcr_shadow.locations (orbit_thf T))) vc.
have vp := valid_package_inject_locations _ _ _ _ _ hu
  (pack_valid (smtcr_rom.SMTCR_rom (orbit_thf T) C p q b)).
apply: (Pr_code_heap_observe _ _ _ (valid_code_link _ _ _ _ _ _ hv vp)).
exact: transfer_empty_observe hu.
Qed.

End Locations.
