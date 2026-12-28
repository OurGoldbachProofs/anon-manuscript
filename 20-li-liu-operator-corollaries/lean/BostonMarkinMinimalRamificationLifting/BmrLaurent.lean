import BostonMarkinMinimalRamificationLifting.BmrMatrixDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {I σ : Type} [Fintype I] [DecidableEq I] [Finite σ]

theorem laurent_jacobian {K F : Type} [Field F] [Fintype F] [Field K]
    (M : Matrix I I (MvPolynomial σ F)) (e : F →+* LaurentSeries K)
    (t : σ → LaurentSeries K) (ht : ((eval₂Hom e t).mapMatrix M).det ≠ 0)
    (cost : σ → I → ℕ) (h : ∀ x i j, (M i j).degreeOf x ≤ cost x j)
    (hd : ∀ x, (∑ j, cost x j) < Fintype.card F) :
    ∃ a : σ → F, ∀ b : I → F, ∃! x, b + ((eval a).mapMatrix M).mulVec x = 0 :=
  one_choice_all_targets M e t ht fun x =>
    (determinant_budget M x _ (h x)).trans_lt (hd x)

theorem prime_tensor {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (M : Matrix I I (MvPolynomial σ (ZMod p))) (t : σ → LaurentSeries K)
    (ht : ((eval₂Hom ((HahnSeries.C (Γ := ℤ)).comp (ZMod.castHom (dvd_refl p) K)) t).mapMatrix M).det ≠ 0)
    (S : σ → Finset I) (hs : ∀ x, (S x).card < p)
    (h : ∀ x i j, (M i j).degreeOf x ≤ if j ∈ S x then 1 else 0) :
    ∃ a : σ → ZMod p, ∀ b : I → ZMod p, ∃! u, b + ((eval a).mapMatrix M).mulVec u = 0 := by
  refine one_choice_all_targets M _ t ht ?_
  intro x
  rw [ZMod.card]
  exact (sparse_budget M x _ (h x)).trans_lt (hs x)

end BostonMarkinMinimalRamificationLifting

end
