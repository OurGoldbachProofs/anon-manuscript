import SerreConjectureIITrialityAndExceptional.SctLeadingTerm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Valuation

open HahnSeries

noncomputable def axis (i : Fin 4) : F := single (toLex (Pi.single i 1)) 1

noncomputable def coeffs (a b c d : F) : Fin 6 → F := ![a,b,-(a*b),-c,-d,c*d]

noncomputable def weights := coeffs (axis 0) (axis 1) (axis 2) (axis 3)

theorem discriminant (a b c d : F) : -(∏ i, coeffs a b c d i) = (a*b*c*d)^2 := by
  simp [Fin.prod_univ_succ,coeffs]
  ring

theorem stablePfister (a b c d t u : F) (x : Fin 6 → F) :
    t^2 - u^2 + (QuadraticMap.weightedSumSquares F (coeffs a b c d)) x =
      (t^2 - c*x 3^2 - d*x 4^2 + c*d*x 5^2) -
      (u^2 - a*x 0^2 - b*x 1^2 + a*b*x 2^2) := by
  simp [QuadraticMap.weightedSumSquares_apply,coeffs, Fin.sum_univ_succ]
  ring

theorem weight_ne (i : Fin 6) : weights i ≠ 0 := by
  have h (j : Fin 4) : axis j ≠ 0 := single_ne_zero one_ne_zero
  fin_cases i <;> simp [weights,coeffs,h]

def residues : Fin 6 → Fin 4 → ℤ :=
  ![![1,0,0,0],![0,1,0,0],![1,1,0,0],![0,0,1,0],![0,0,0,1],![0,0,1,1]]

theorem valuation (i : Fin 6) : ofLex (weights i).order = residues i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [weights,coeffs,axis,residues,single_mul_single,order_single] <;> decide

theorem anisotropic : (QuadraticMap.weightedSumSquares F weights).Anisotropic := by
  apply diagonal weights weight_ne
  intro i j a b e
  have sep : ∀ l m : Fin 6, (∀ k, residues l k % 2 = residues m k % 2) → l = m := by decide
  apply sep
  intro k
  have hh := congrFun (congrArg ofLex e) k
  simp only [ofLex_add, Pi.add_apply, valuation] at hh
  omega

end SerreConjectureIITrialityAndExceptional.Valuation
