import NoetherCalogeroMoserAndBrauerObstructions.NcmCSkewReduction
import NoetherCalogeroMoserAndBrauerObstructions.NcmCSkewShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix

variable {F : Type*} [Field F]

theorem det_rankOne_symmetrization_isSquare (h₂ : (2 : F) ≠ 0)
    (n : ℕ) (B : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (h : ∀ i j, B i j + B j i = 2 * v i * v j) : IsSquare B.det := by
  induction n with
  | zero => rw [det_fin_zero]; exact IsSquare.one
  | succ n ih =>
    by_cases hv : ∀ i, v i = 0
    · have hB : ∀ i j, B i j + B j i = 0 := by
        intro i j
        rw [h, hv i, mul_zero, zero_mul]
      rcases Nat.even_or_odd n with he | ho
      · have hodd : Odd (n+1) := by
          obtain ⟨t,ht⟩ := he
          exact ⟨t, by rw [ht, two_mul]⟩
        rw [Skew.oddSkewZero h₂ hodd B hB]
        exact IsSquare.zero
      · rw [← Skew.skewUpdateDet h₂ ho B hB 0]
        exact Skew.reduceSquare h₂ ih _ (Skew.unitColumn 0) (Skew.skewUpdatePair B hB 0)
          0 (by simp [Skew.unitColumn])
    · obtain ⟨i,hi⟩ := not_forall.mp hv
      exact Skew.reduceSquare h₂ ih B v h i hi

/-- Over any field of characteristic different from two, the determinant
of a rank-one symmetric matrix minus a skew matrix is a square. -/
theorem det_rankOne_sub_skew_isSquare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) (v : ι → F) (h₂ : (2 : F) ≠ 0) (hA : A.transpose = -A) :
    IsSquare (Matrix.vecMulVec v v - A).det := by
  let e := (Fintype.equivFin ι).symm
  rw [← det_submatrix_equiv_self e]
  apply det_rankOne_symmetrization_isSquare h₂ _ _ (v ∘ e)
  intro i j
  have ht : A (e j) (e i) = -A (e i) (e j) :=
    congrArg (fun M : Matrix ι ι F => M (e i) (e j)) hA
  simp only [submatrix_apply, Matrix.sub_apply, vecMulVec_apply, Function.comp_apply, ht]
  ring

end NoetherCalogeroMoserAndBrauerObstructions
