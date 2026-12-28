import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgCommon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {S T : EdgeFamily V}

theorem algPileReindex (S : EdgeFamily V) :
    edgePile S = Finset.univ.val.map (fun e : S => edgeOrbit (S.erase e.val)) := by
  rw [← Finset.attach_eq_univ, edgePile]
  have h : S.attach.val.map (fun e => e.val) = S.val := Multiset.attach_map_val _
  conv_lhs => rw [← h, Multiset.map_map]
  rfl

theorem algEdgeCoordinates {S T : EdgeFamily V} (h : edgePile S = edgePile T) :
    ∃ q : S ≃ T, ∀ e : S, edgeOrbit (S.erase e.val) = edgeOrbit (T.erase (q e).val) := by
  let r : S ≃ T := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, edgePile_size S T h])
  have hr : (Finset.univ : Finset T).val = Finset.univ.val.map r :=
    (congrArg Finset.val (Finset.map_univ_equiv r)).symm
  rw [algPileReindex, algPileReindex, hr, Multiset.map_map, labelMultiset] at h
  obtain ⟨p,hp⟩ := h
  exact ⟨p.trans r, hp⟩

theorem algOrbitSmall (hs : ∀ x, s(x,x) ∉ S) (ht : ∀ x, s(x,x) ∉ T)
    (hn : S.card ≤ 3) (q : S ≃ T) (hc : algCommon S = algCommon T)
    (hd : ∀ e : S, 2 < S.card → algCommon (S.erase e.val) = algCommon (T.erase (q e).val)) :
    edgeOrbit S = edgeOrbit T := by
  apply algTagIso q
  intro R hr
  by_cases he : R = S
  · rw [he, algExtendImage, hc]
  have hl := Finset.card_lt_card (show R ⊂ S from Finset.ssubset_iff_subset_ne.mpr ⟨hr,he⟩)
  by_cases hz : R.card = 0
  · rw [Finset.card_eq_zero.mp hz, Finset.image_empty]
  by_cases ho : R.card = 1
  · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp ho
    have hm := hr (Finset.mem_singleton_self e)
    rw [Finset.image_singleton, algCommonSingle S hs hm, algCommonSingle T ht]
    simpa only [algExtend, dite_eq_left hm] using (q ⟨e,hm⟩).property
  obtain ⟨e,he',he''⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  let a : S := ⟨e,he'⟩
  have ha : R = S.erase a.val := Finset.eq_of_subset_of_card_le
    (Finset.subset_erase.mpr ⟨hr,he''⟩) (by rw [Finset.card_erase_of_mem a.property]; omega)
  rw [ha, algExtendErase, hd a (by omega)]

theorem algSmallIso (hs : ∀ x, s(x,x) ∉ S) (ht : ∀ x, s(x,x) ∉ T)
    (hn : S.card ≤ 3) (h : edgePile S = edgePile T) (hc : algCommon S = algCommon T) :
    edgeOrbit S = edgeOrbit T := by
  obtain ⟨q,hq⟩ := algEdgeCoordinates h
  exact algOrbitSmall hs ht hn q hc fun e _ => algCommonOrbit (hq e)

end GraphReconstructionDeckAndAlgebraicSystems
