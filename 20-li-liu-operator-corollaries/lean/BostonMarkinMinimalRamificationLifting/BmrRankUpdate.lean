import BostonMarkinMinimalRamificationLifting.BmrSchurBudget
import BostonMarkinMinimalRamificationLifting.BmrMatrixDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {I J σ F K : Type} [Field F] [Fintype F] [Field K] [Finite σ]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem low_rank_descent (A : Matrix I I (MvPolynomial σ F)) (B : Matrix I J (MvPolynomial σ F))
    (C : Matrix J I (MvPolynomial σ F)) (e : F →+* LaurentSeries K) (t : σ → LaurentSeries K)
    (ht : ((eval₂Hom e t).mapMatrix (A - B*C)).det ≠ 0)
    (ha : ∀ x i j, (A i j).degreeOf x = 0) (hc : ∀ x i j, (C i j).degreeOf x = 0)
    (hb : ∀ x i j, (B i j).degreeOf x ≤ 1) (hr : Fintype.card J < Fintype.card F) :
    ∃ v : σ → F, ∀ b : I → F, ∃! u, b + ((eval v).mapMatrix (A - B*C)).mulVec u = 0 := by
  apply one_choice_all_targets _ e t ht
  intro x
  apply (schur_budget A B C x (fun _ => 1) (ha x) (hc x) (hb x)).trans_lt
  simpa using hr

end BostonMarkinMinimalRamificationLifting

end
