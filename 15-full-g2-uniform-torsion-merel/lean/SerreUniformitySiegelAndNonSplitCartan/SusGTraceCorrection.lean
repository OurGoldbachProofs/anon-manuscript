import SerreUniformitySiegelAndNonSplitCartan.SusGReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

local notation "Mat" => Matrix (Fin 2) (Fin 2)
variable {R : Type*} [CommRing R]

theorem traceGain {n : ℕ} (hn : 1 ≤ n) (t a b c d : R)
    (h : (t^n*a + 1)*(t^n*d + 1) - t^n*b*(t^n*c) = 1) :
    t^(n+1) ∣ t^n*d - t^n*(-a) := by
  refine dvd_trans (pow_dvd_pow t (show n+1 ≤ n+n by omega)) ?_
  refine ⟨b*c - a*d, ?_⟩
  rw [pow_add]
  linear_combination h

theorem traceCorrection (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (A : SL(2, R))
    (h : (p : Mat R)^n ∣ A.val - 1) :
    ∃ a b c : R, (p : Mat R)^(n+1) ∣ A.val - 1 - (p : Mat R)^n * !![a,b;c,-a] := by
  obtain ⟨M, hM⟩ := h
  have hd := A.property
  rw [sub_eq_iff_eq_add.mp hM, Matrix.det_fin_two] at hd
  simp only [Matrix.add_apply, castMulEntry, Matrix.one_apply, Fin.isValue,
    zero_ne_one, one_ne_zero, ↓reduceIte, add_zero] at hd
  obtain ⟨d, ed⟩ := traceGain hn (p : R) (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd
  refine ⟨M 0 0, M 0 1, M 1 0, !![0,0;0,d], ?_⟩
  rw [hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castMulEntry]
  simpa using ed

end SerreUniformitySiegelAndNonSplitCartan.Adelic
