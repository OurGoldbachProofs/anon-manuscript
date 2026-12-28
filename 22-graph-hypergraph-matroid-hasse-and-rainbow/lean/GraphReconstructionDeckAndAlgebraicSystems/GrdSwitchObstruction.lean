import GraphReconstructionDeckAndAlgebraicSystems.GrdSwitchGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

def jointDegree (b : Bool) (i : Joint) : ℤ := ∑ j, jointMatrix b i j

theorem jointDegreeIso (p : jointGraph false ≃g jointGraph true) (i : Joint) :
    jointDegree false i = jointDegree true (p i) := by
  apply Fintype.sum_equiv p.toEquiv
  intro j
  exact if_congr p.map_rel_iff.symm rfl rfl

theorem jointLeftWitness : jointDegree false 0 = 6 ∧
    ∀ i j : Joint, jointEdge false 0 i → jointEdge false i j →
      ∃ k : Joint, k ≠ i ∧ jointEdge false j k := by
  decide +kernel

theorem jointRightWitness : ∀ v : Joint, jointDegree true v = 6 →
    ∃ i j : Joint, jointEdge true v i ∧ jointEdge true i j ∧
      ∀ k : Joint, jointEdge true j k → k = i := by
  decide +kernel

theorem jointNoniso : ¬Nonempty (jointGraph false ≃g jointGraph true) := by
  rintro ⟨p⟩
  obtain ⟨a, b, ha, hb, he⟩ := jointRightWitness (p 0)
    ((jointDegreeIso p 0).symm.trans jointLeftWitness.1)
  obtain ⟨i, rfl⟩ := p.surjective a
  obtain ⟨j, rfl⟩ := p.surjective b
  obtain ⟨k, hk, h⟩ := jointLeftWitness.2 i j (p.map_rel_iff.mp ha) (p.map_rel_iff.mp hb)
  exact hk (p.injective (he (p k) (p.map_rel_iff.mpr h)))

end GraphReconstructionDeckAndAlgebraicSystems
