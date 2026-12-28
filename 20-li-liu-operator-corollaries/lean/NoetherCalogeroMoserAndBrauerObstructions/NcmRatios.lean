import NoetherCalogeroMoserAndBrauerObstructions.NcmFCoordinates
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open MvPolynomial Matrix
variable (k : Type*) [Field k] (n : ℕ)

def stepRatio (i : Fin n) : ratField k n :=
  if i.val = 0 then rootVar k n i else
    rootVar k n i / rootVar k n ⟨i.val - 1, by omega⟩

theorem ratio_generate (i : Fin n) :
    rootVar k n i ∈ IntermediateField.adjoin k (Set.range (stepRatio k n)) := by
  have hz : stepRatio k n i ∈ IntermediateField.adjoin k (Set.range (stepRatio k n)) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  unfold stepRatio at hz
  split at hz
  · exact hz
  · rename_i hi
    let j : Fin n := ⟨i.val-1, by omega⟩
    have hj := ratio_generate j
    have r := IntermediateField.mul_mem _ hz hj
    rw [div_mul_cancel₀ _ (rootVar_ne_zero k n j)] at r
    exact r
termination_by i.val
decreasing_by omega

theorem ratio_independent : AlgebraicIndependent k (stepRatio k n) := by
  have he : permFixed k n ⊥ = IntermediateField.adjoin k (Set.range (stepRatio k n)) := by
    apply le_antisymm
    · intro x _
      obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) k) x
      have hp (u : MvPolynomial (Fin n) k) : algebraMap _ (ratField k n) u ∈
          IntermediateField.adjoin k (Set.range (stepRatio k n)) := by
        induction u using MvPolynomial.induction_on with
        | C a =>
          rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
          exact IntermediateField.algebraMap_mem _ _
        | add a b ha hb => rw [map_add]; exact IntermediateField.add_mem _ ha hb
        | mul_X a i ha => rw [map_mul]; exact IntermediateField.mul_mem _ ha (ratio_generate k n i)
      exact IntermediateField.div_mem _ (hp p) (hp q)
    · intro x _
      simp [mem_permFixed]
  exact (permFixed_transcendenceBasis k n ⊥ _ he).1

theorem ratio_monomial (i j : Fin n) (h : i < j) :
    ∃ p : MvPolynomial (Fin n) k, constantCoeff p = 0 ∧
      aeval (stepRatio k n) p = rootVar k n j / rootVar k n i := by
  let l : Fin n := ⟨j.val - 1, by omega⟩
  have hz : stepRatio k n j = rootVar k n j / rootVar k n l := ite_eq_right (by omega)
  by_cases e : i = l
  · exact ⟨X j, by simp, by rw [aeval_X, hz, e]⟩
  · obtain ⟨p,hp,he⟩ := ratio_monomial i l (by have hl : l.val = j.val - 1 := rfl; omega)
    exact ⟨X j * p, by simp, by rw [map_mul, aeval_X, hz, he,
      div_mul_div_cancel₀ (rootVar_ne_zero k n l)]⟩
termination_by j.val
decreasing_by omega

end

end NoetherCalogeroMoserAndBrauerObstructions
