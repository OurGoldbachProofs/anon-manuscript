import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.Valuation

open HahnSeries

abbrev Value := Lex (Fin 4 → ℤ)
abbrev F := HahnSeries Value ℚ

theorem uniqueOrder {ι : Type} [Fintype ι] (f : ι → F)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → (f i).order = (f j).order → i = j)
    (e : ∑ i, f i = 0) : ∀ i, f i = 0 := by
  classical
  intro k
  by_contra hk
  let U := Finset.univ.filter (fun i => f i ≠ 0)
  have hu : k ∈ U := by simp [U,hk]
  obtain ⟨i,hi,m⟩ := Finset.exists_min_image U (fun i => (f i).order) ⟨k,hu⟩
  have hn := (Finset.mem_filter.mp hi).2
  apply hn
  rw [← coeff_order_eq_zero]
  have l : (∑ j, f j).coeff (f i).order = 0 := by rw [e]; rfl
  rw [coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at l
  · exact l
  intro j hj ne
  by_cases z : f j = 0
  · rw [z]; rfl
  have le := m j (Finset.mem_filter.mpr ⟨hj,z⟩)
  exact coeff_eq_zero_of_lt_order (lt_of_le_of_ne le (fun w => ne (h j i z hn w.symm)))

theorem diagonal {ι : Type} [Fintype ι] (u : ι → F) (nz : ∀ i, u i ≠ 0)
    (sep : ∀ i j (a b : Value), (u i).order + (a+a) = (u j).order + (b+b) → i = j) :
    (QuadraticMap.weightedSumSquares F u).Anisotropic := by
  intro x e
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul] at e
  have unique : ∀ i j, u i * (x i * x i) ≠ 0 → u j * (x j * x j) ≠ 0 →
      (u i * (x i * x i)).order = (u j * (x j * x j)).order → i = j := by
    intro i j hi hj he
    have xi : x i ≠ 0 := fun h => hi (by rw [h,zero_mul,mul_zero])
    have xj : x j ≠ 0 := fun h => hj (by rw [h,zero_mul,mul_zero])
    rw [order_mul (nz i) (mul_ne_zero xi xi), order_mul (nz j) (mul_ne_zero xj xj),
      order_mul xi xi, order_mul xj xj] at he
    exact sep i j _ _ he
  funext i
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp (uniqueOrder _ unique e i)).resolve_left (nz i))

end SerreConjectureIITrialityAndExceptional.Valuation
