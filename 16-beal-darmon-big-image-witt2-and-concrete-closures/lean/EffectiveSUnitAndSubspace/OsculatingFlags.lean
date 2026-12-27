import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.OsculatingFlags

/-! Rank growth and the local determinant identities for adapted derivative columns. -/

variable {F : Type*} [Field F] {n : ℕ}

/-- The flag of spaces spanned by derivatives starts in rank one and cannot stall
below full rank when the derivative-stable span has no proper constant envelope. -/
theorem full_flag (V : ℕ → Submodule F (Fin n → F))
    (first : Module.finrank F (V 0) = 1)
    (grow : ∀ j, V j ≠ ⊤ → V j < V (j+1))
    (inc : Monotone V) : V (n-1) = ⊤ := by
  have ranks (j : ℕ) (hj : V j ≠ ⊤) : j + 1 ≤ Module.finrank F (V j) := by
    induction j with
    | zero => simp [first]
    | succ j ih =>
      have ht : V j ≠ ⊤ := by
        intro he
        apply hj
        exact top_unique (he ▸ inc (Nat.le_succ j))
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt (ih ht) (Submodule.finrank_lt_finrank_of_lt (grow j ht)))
  by_contra hn
  apply hn
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (V (n-1)).finrank_le
  rw [Module.finrank_pi, Fintype.card_fin]
  have := ranks (n-1) hn
  omega

/-- A constant linear equation annihilating every column also annihilates the lift. -/
theorem annihilates_first (V : ℕ → Submodule F (Fin n → F))
    (inc : Monotone V) (u : Fin n → F) (hu : u ∈ V 0)
    (L : (Fin n → F) →ₗ[F] F) (j : ℕ) (hL : V j ≤ LinearMap.ker L) :
    L u = 0 := hL (inc (Nat.zero_le j) hu)

theorem change_representative (A : Matrix (Fin n) (Fin n) F) (i j : Fin n)
    (h : j < i) (c : F) :
    (A.updateCol i (fun k => A k i + c • A k j)).det = A.det :=
  A.det_updateCol_add_smul_self h.ne' c

theorem row_and_column_factors (A : Matrix (Fin n) (Fin n) F) (r c : Fin n → F) :
    (Matrix.of fun i j => r i * (c j * A i j)).det =
    (∏ i, r i) * (∏ j, c j) * A.det := by
  let B := Matrix.of fun i j => c j * A i j
  change (Matrix.of fun i j => r i * B i j).det = _
  rw [Matrix.det_mul_column, show B.det = _ from Matrix.det_mul_row c A, mul_assoc]

theorem frame_factorization (A L B : Matrix (Fin n) (Fin n) F) (r c : Fin n → F)
    (he : L * A = Matrix.of fun i j => r i * (c j * B i j)) :
    L.det * A.det = (∏ i, r i) * (∏ j, c j) * B.det := by
  rw [← Matrix.det_mul, he, row_and_column_factors]

theorem order_cost (weight : Fin n → ℝ) (bound : ∀ j, weight j ≤ n - (1 : ℝ)) :
    ∑ j, weight j ≤ (n : ℝ) * (n - 1) := by
  simpa using Finset.sum_le_card_nsmul Finset.univ weight (n - (1 : ℝ)) (fun j _ => bound j)

/-- Summing local logarithmic determinant estimates, with the product formula
for the single global determinant. The index set contains every nonzero term. -/
theorem product_formula_bound {V : Type*} (places : Finset V)
    (logdet norm proximity error : V → ℝ) (jet : V → Fin n → ℝ)
    (pf : ∑ v ∈ places, logdet v = 0)
    (estimate : ∀ v ∈ places, logdet v ≤
      (n : ℝ) * norm v - proximity v + ∑ j, jet v j + error v)
    (cost : ℝ) (hc : ∀ j, ∑ v ∈ places, jet v j ≤ cost) :
    ∑ v ∈ places, proximity v ≤
      (n : ℝ) * (∑ v ∈ places, norm v) + n * cost + ∑ v ∈ places, error v := by
  have h := Finset.sum_le_sum estimate
  rw [pf, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_comm (s := places) (t := Finset.univ) (f := jet)] at h
  have hs : (∑ j, ∑ v ∈ places, jet v j) ≤ (n : ℝ) * cost := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)
  linarith

end EffectiveSUnitAndSubspace.OsculatingFlags

#print axioms EffectiveSUnitAndSubspace.OsculatingFlags.full_flag
#print axioms EffectiveSUnitAndSubspace.OsculatingFlags.annihilates_first
#print axioms EffectiveSUnitAndSubspace.OsculatingFlags.change_representative
#print axioms EffectiveSUnitAndSubspace.OsculatingFlags.row_and_column_factors
#print axioms EffectiveSUnitAndSubspace.OsculatingFlags.frame_factorization
#print axioms EffectiveSUnitAndSubspace.OsculatingFlags.order_cost
#print axioms EffectiveSUnitAndSubspace.OsculatingFlags.product_formula_bound
