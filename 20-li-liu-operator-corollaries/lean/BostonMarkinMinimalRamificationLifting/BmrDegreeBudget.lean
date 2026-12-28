import BostonMarkinMinimalRamificationLifting.BmrGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {I σ K : Type} [Field K] [Fintype I] [DecidableEq I]

theorem sign_preserves (u : ℤˣ) (P : MvPolynomial σ K) (x : σ) :
    (u • P).degreeOf x = P.degreeOf x := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp [degreeOf_neg]

theorem determinant_budget (M : Matrix I I (MvPolynomial σ K))
    (x : σ) (cost : I → ℕ) (h : ∀ i j, (M i j).degreeOf x ≤ cost j) :
    M.det.degreeOf x ≤ ∑ j, cost j := by
  rw [Matrix.det_apply]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro e _
  rw [sign_preserves]
  exact (degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum fun i _ => h (e i) i)

theorem sparse_budget (M : Matrix I I (MvPolynomial σ K))
    (x : σ) (S : Finset I) (h : ∀ i j, (M i j).degreeOf x ≤ if j ∈ S then 1 else 0) :
    M.det.degreeOf x ≤ S.card := by
  have hb := determinant_budget M x (fun j => if j ∈ S then 1 else 0) h
  simpa using hb

end BostonMarkinMinimalRamificationLifting

end
