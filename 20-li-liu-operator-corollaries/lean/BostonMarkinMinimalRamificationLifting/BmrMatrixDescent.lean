import BostonMarkinMinimalRamificationLifting.BmrPolynomialLift
import BostonMarkinMinimalRamificationLifting.BmrLinearSolve
import BostonMarkinMinimalRamificationLifting.BmrDegreeBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {I σ F K : Type} [Finite σ] [Field F] [Fintype F] [Field K]
variable [Fintype I] [DecidableEq I]

theorem matrix_descent (M : Matrix I I (MvPolynomial σ F)) (e : F →+* K) (t : σ → K)
    (ht : ((eval₂Hom e t).mapMatrix M).det ≠ 0)
    (hd : ∀ i, M.det.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, ((eval a).mapMatrix M).det ≠ 0 := by
  rw [← RingHom.map_det] at ht
  obtain ⟨v,hv⟩ := perturb_descend M.det e t ht hd
  exact ⟨v,by rwa [← RingHom.map_det]⟩

theorem one_choice_all_targets (M : Matrix I I (MvPolynomial σ F)) (e : F →+* K) (t : σ → K)
    (ht : ((eval₂Hom e t).mapMatrix M).det ≠ 0)
    (hd : ∀ i, M.det.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, ∀ b : I → F, ∃! x, b + ((eval a).mapMatrix M).mulVec x = 0 := by
  obtain ⟨a,ha⟩ := matrix_descent M e t ht hd
  exact ⟨a,solve_residual _ ha⟩

end BostonMarkinMinimalRamificationLifting

end
