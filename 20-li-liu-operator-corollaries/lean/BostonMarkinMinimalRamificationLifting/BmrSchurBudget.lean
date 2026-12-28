import BostonMarkinMinimalRamificationLifting.BmrDegreeBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {I J σ F : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

-- Only columns of the short factor B pay a degree cost.
theorem schur_budget (A : Matrix I I (MvPolynomial σ F)) (B : Matrix I J (MvPolynomial σ F))
    (C : Matrix J I (MvPolynomial σ F)) (x : σ) (cost : J → ℕ)
    (ha : ∀ i j, (A i j).degreeOf x = 0) (hc : ∀ i j, (C i j).degreeOf x = 0)
    (hb : ∀ i j, (B i j).degreeOf x ≤ cost j) :
    (A - B*C).det.degreeOf x ≤ ∑ j, cost j := by
  rw [← Matrix.det_fromBlocks_one₂₂]
  let w : I ⊕ J → ℕ := Sum.elim (fun _ => 0) cost
  have hw : (∑ i, w i) = ∑ j, cost j := by simp [Fintype.sum_sum_type,w]
  rw [← hw]
  apply determinant_budget
  rintro (i|i) (j|j)
  · exact (ha i j).le
  · exact hb i j
  · exact (hc i j).le
  · change ((1 : Matrix J J (MvPolynomial σ F)) i j).degreeOf x ≤ cost j
    rw [Matrix.one_apply]
    split <;> simp [degreeOf_one, degreeOf_zero]

end BostonMarkinMinimalRamificationLifting

end
