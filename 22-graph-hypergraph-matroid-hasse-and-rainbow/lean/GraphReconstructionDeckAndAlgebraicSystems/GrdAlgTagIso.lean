import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgIncidence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V]

def algExtend {S T : EdgeFamily V} (q : S ≃ T) (e : Sym2 V) : Sym2 V :=
  if h : e ∈ S then (q ⟨e,h⟩).val else e

theorem algExtendImage {S T : EdgeFamily V} (q : S ≃ T) :
    S.image (algExtend q) = T := by
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    simpa only [algExtend, dite_eq_left ha] using (q ⟨a,ha⟩).property
  · intro h
    obtain ⟨a,ha⟩ := q.surjective ⟨e,h⟩
    exact Finset.mem_image.mpr ⟨a.val,a.property, by simp [algExtend,ha]⟩

theorem algExtendErase {S T : EdgeFamily V} (q : S ≃ T) (e : S) :
    (S.erase e.val).image (algExtend q) = T.erase (q e).val := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    simp only [algExtend, dite_eq_left ha]
    exact Finset.mem_erase.mpr ⟨fun h => hne
      (congrArg Subtype.val (q.injective (Subtype.ext h))), (q ⟨a,ha⟩).property⟩
  · intro hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨a,ha⟩ := q.surjective ⟨x,hx⟩
    have ne : a.val ≠ e.val := fun h => hne
      (congrArg Subtype.val (ha.symm.trans (congrArg q (Subtype.ext h))))
    exact Finset.mem_image.mpr ⟨a.val,Finset.mem_erase.mpr ⟨ne,a.property⟩,
      by simp [algExtend,ha]⟩

variable [Fintype V]

-- All intersection sizes of the indexed edge family determine its labelled
-- incidence matrix up to a permutation of rows. This allows isolated vertices.
theorem algTagIso {S T : EdgeFamily V} (q : S ≃ T)
    (h : ∀ R ⊆ S, algCommon R = algCommon (R.image (algExtend q))) :
    edgeOrbit S = edgeOrbit T := by
  obtain ⟨p,hp⟩ := fiberPermutation _ _ (algTagCounts _ h)
  apply (edgeOrbit_eq S T).mpr
  refine ⟨p, ?_⟩
  have he (e : Sym2 V) (he : e ∈ S) : Sym2.map p e = algExtend q e := by
    apply Sym2.ext
    intro y
    obtain ⟨x,rfl⟩ := p.surjective y
    have heq := congrArg (fun R => e ∈ R) (hp x)
    simpa [Sym2.mem_map, algTag, he] using heq
  rw [← algExtendImage q, edgeMove, Finset.map_eq_image]
  exact Finset.image_congr (fun e h' => he e h')

end GraphReconstructionDeckAndAlgebraicSystems
