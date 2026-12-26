import AlgebraicLifting.Resultants.DiscriminantCriterion

/-! # A smooth conic whose gradient resultant vanishes in characteristic two -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

namespace BinaryCharacteristic

def conic (K : Type) [Field K] : Form K := X 0 * X 1 + X 2 ^ 2

theorem degree (K : Type) [Field K] : (conic K).IsHomogeneous 2 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).add (isHomogeneous_X_pow _ _)

theorem smooth (K : Type) [Field K] : ¬ HasSingularPoint (conic K) := by
  rintro ⟨x,hx,hf,hg⟩
  have h₀ := hg 0
  have h₁ := hg 1
  simp [conic,pderiv_X] at h₀ h₁
  have h₂ : x 2 = 0 := by simpa [conic,h₀] using hf
  apply hx
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂]

theorem bad_gradient (K : Type) [Field K] [CharP K 2] :
    gradientResultant 2 (by decide) (conic K) = 0 := by
  apply resultant_zero_of_root (d := fun _ => 2 - 1)
    (f := fun i => pderiv i (conic K)) (fun _ => by decide) (fun _ => (degree K).pderiv)
  refine ⟨![0,0,1],fun h => ?_,fun i => ?_⟩
  · have he := congrFun h 2
    simp at he
  fin_cases i <;> simp [conic,pderiv_X, CharTwo.two_eq_zero]

theorem gradient_false_positive (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    gradientResultant 2 (by decide) (conic K) = 0 ∧
      singularityResultant 2 (by decide) (conic K) ≠ 0 :=
  ⟨bad_gradient K, fun h => smooth K ((discriminant_criterion _ (degree K)).mp h)⟩

end BinaryCharacteristic

end AlgebraicLifting.Resultants
