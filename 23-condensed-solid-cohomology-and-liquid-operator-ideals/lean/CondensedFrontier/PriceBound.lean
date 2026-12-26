import CondensedFrontier.PriceMatrix

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal
open CondensedAnalytic.LiquidTheory.Spectrum

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}

theorem composition (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ (5399433/3200000) * nu A (1/2) * nu D (1/2) := by
  rw [← C_value]
  have hc : MatrixPrice E G C := fun {_ _ _ _ _} hu hv hφ hz hM =>
    matrix hu hv hφ hz hM
  have cp := pow_nonneg C_pos.le 3
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf hd (mul_nonneg cp (le_csInf ha (prices_nn _ _)))
  rintro _ ⟨ψ,t,hg,ht,rfl⟩
  rw [mul_right_comm]
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf ha
    (mul_nonneg cp (magnitude_nn _ (size_nn _ _)))
  rintro _ ⟨φ,s,hf,hs,rfl⟩
  rw [mul_right_comm]
  exact lift_to_countable C_pos hc hf hg hs ht

theorem upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (hp : 0 < nu A (1/2)*nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2)*nu D (1/2)) ≤ 5399433/3200000 := by
  rw [div_le_iff₀ hp,← mul_assoc]
  exact composition ha hd

theorem barrier (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (hp : 0 < nu A (1/2)*nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2)*nu D (1/2)) < 16873253/10000000 :=
  (upper ha hd hp).trans_lt (by norm_num)

end CondensedFrontier.Price
