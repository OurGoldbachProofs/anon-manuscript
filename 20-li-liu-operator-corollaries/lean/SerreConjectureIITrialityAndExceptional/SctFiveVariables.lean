import SerreConjectureIITrialityAndExceptional.SctParaHurwitz
import SerreConjectureIITrialityAndExceptional.SctHyperbolic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)

def SmallU (K : Type) [Field K] : Prop :=
  ∀ Q : QuadraticForm K (Fin 5 → K), ∃ x, x ≠ 0 ∧ Q x = 0

def pad (x : Fin 5 → K) : O K := ![x 0,x 1,x 2,x 3,x 4,0,0,0]

theorem uBound (u : SmallU K) (h : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (paraHurwitz a b c h ha hb hc).Hyperbolic := by
  apply SymCompAlgebra.hyperbolic_of_isotropic
  obtain ⟨x,hx,e⟩ := u (QuadraticMap.weightedSumSquares K ![1,-a,-b,a*b,-c])
  refine ⟨pad x, fun he => hx ?_, ?_⟩
  · funext i
    fin_cases i
    · simpa [pad] using congrFun he 0
    · simpa [pad] using congrFun he 1
    · simpa [pad] using congrFun he 2
    · simpa [pad] using congrFun he 3
    · simpa [pad] using congrFun he 4

  · change norm a b c (pad x) = 0
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ] at e
    simp [pad, norm]
    linear_combination e

theorem splitWitness : ∃ x : O K, x ≠ 0 ∧ norm a b 1 x = 0 := by
  refine ⟨![1,0,0,0,1,0,0,0],fun h => ?_,by simp [norm]⟩
  simpa using congrFun h 0

theorem definite (x : O ℝ) (h : norm (-1) (-1) (-1) x = 0) : x = 0 := by
  simp [norm] at h
  funext i
  fin_cases i <;> simp <;> nlinarith

end SerreConjectureIITrialityAndExceptional.Oct
