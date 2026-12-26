import CondensedApex.UpperMatrix

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal
open CondensedAnalytic.LiquidTheory.Spectrum

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}

theorem transfer {r : ℝ} (hr : 0 < r) (h : MatrixPrice E G r)
    (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ r^3 * nu A (1/2) * nu D (1/2) := by
  have cp := pow_nonneg hr.le 3
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf hd (mul_nonneg cp (le_csInf ha (prices_nn _ _)))
  rintro _ ⟨ψ,t,hg,ht,rfl⟩
  rw [mul_right_comm]
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf ha
    (mul_nonneg cp (magnitude_nn _ (size_nn _ _)))
  rintro _ ⟨φ,s,hf,hs,rfl⟩
  rw [mul_right_comm]
  exact lift_to_countable hr h hf hg hs ht

theorem composition (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ 674919/400000 * nu A (1/2) * nu D (1/2) := by
  have h : MatrixPrice E G price :=
    fun {_ _ _ _ _} hu hv hφ hz hM => rectangle hu hv hφ hz hM
  rw [show (674919:ℝ)/400000 = price^3 by rw [price_eq]; norm_num]
  exact transfer price_pos h ha hd

theorem upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (hp : 0 < nu A (1/2)*nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2)*nu D (1/2)) ≤ 674919/400000 := by
  rw [div_le_iff₀ hp,← mul_assoc]
  exact composition ha hd

theorem strict_improvement : (674919:ℝ)/400000 < 5399433/3200000 := by norm_num

end CondensedApex.Scale
