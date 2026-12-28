module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- On the overlap the coefficient of each power of the fibre variable
is a Laurent polynomial. An exponent is a boundary if either chart
allows it. -/
def chartBoundaries (d : ℕ) : Submodule ℂ (ℤ →₀ ℂ) where
  carrier := {a | ∀ n : ℤ, -(d : ℤ) < n → n < 0 → a n = 0}
  add_mem' := by
    intro a b ha hb n h g
    simp [ha n h g, hb n h g]
  zero_mem' := by simp
  smul_mem' := by
    intro r a ha n h g
    simp [ha n h g]

noncomputable def gapMap (d : ℕ) : (ℤ →₀ ℂ) →ₗ[ℂ] (Fin (d-1) → ℂ) where
  toFun a i := a (-(i.val : ℤ)-1)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem gap_ker (d : ℕ) : LinearMap.ker (gapMap d) = chartBoundaries d := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h n hn h0
    let i : Fin (d-1) := ⟨(-n-1).toNat, by omega⟩
    have e : -(i.val : ℤ) - 1 = n := by dsimp [i]; omega
    rw [← e]
    exact congrFun h i
  · intro h
    funext i
    exact h _ (by omega) (by omega)

theorem gap_surjective (d : ℕ) : Function.Surjective (gapMap d) := by
  intro f
  refine ⟨∑ i, Finsupp.single (-(i.val : ℤ)-1) (f i), ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [gapMap]
  · intro i _ h
    have e : -(i.val : ℤ)-1 ≠ -(j.val : ℤ)-1 := by omega
    simp [gapMap, e]
  · simp

theorem chart_dimension (d : ℕ) :
    Module.finrank ℂ ((ℤ →₀ ℂ) ⧸ chartBoundaries d) = d - 1 := by
  rw [← gap_ker, (LinearMap.quotKerEquivOfSurjective _ (gap_surjective d)).finrank_eq]
  simp

end Spm
