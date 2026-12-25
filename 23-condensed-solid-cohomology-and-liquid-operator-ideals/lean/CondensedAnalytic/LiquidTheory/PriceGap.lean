import CondensedAnalytic.LiquidTheory.TwoAtomExample

/-! An unconditional lower bound for every output expansion. -/
noncomputable section
open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.ProductIdeal
open scoped ENNReal
namespace CondensedAnalytic.LiquidTheory.Price
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem output_cost {φ : ℕ → Source →L[ℝ] ℝ} {y : ℕ → Target}
    (hs : HasSum (atoms φ y) result) (hm : Moment (size φ y) (1/3)) :
    (43/5)^3 < magnitude (1/3) (size φ y) := by
  let v (i) := size φ y i ^ ((1:ℝ)/3)
  let x (k l : Fin 2) (i : ℕ) := entry two two (k,l) (atoms φ y i)
  have he (k l : Fin 2) : HasSum (x k l)
      (if k = 0 then (if l = 0 then 81 else 36) else (if l = 0 then 36 else -16)) := by
    rw [← result_entry k l]
    exact hs.mapL (entry two two (k,l))
  have hx (i) : x 0 0 i * x 1 1 i = x 0 1 i * x 1 0 i := by
    have ha (k l) : x k l i = φ i (axis (two k)) * y i (two l) := rfl
    simp only [ha]
    ring
  have hpow (z : ℝ) (hz : 0 ≤ z) : (z^((1:ℝ)/3))^3 = z := by
    rw [show (1:ℝ)/3 = ((3:ℕ):ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hz (by decide)
  have hb (i) : norm4 (x 0 0 i) (x 0 1 i) (x 1 0 i) (x 1 1 i) ≤ (v i)^3 := by
    have h := cost_entry two two φ y i
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two] at h
    unfold norm4 v
    rw [hpow _ (size_nn ..),add_assoc _ (|x 1 0 i|)]
    exact h
  have h : 43/5 < ∑' i, v i := by
    refine lower (by simpa using he 0 0) (by simpa using he 0 1)
      (by simpa using he 1 0) (by simpa using he 1 1) hx
      (fun i => Real.rpow_nonneg (size_nn ..) _) hm hb
  change _ < (∑' i, v i) ^ (((1:ℝ)/3)⁻¹)
  rw [show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_lt_pow_left₀ h (by norm_num) (by decide)

theorem failure :
    ∃ (A : Source →L[ℝ] Target) (D : Target →L[ℝ] Target), First A ∧ First D ∧
      ∀ (φ : ℕ → Source →L[ℝ] ℝ) (y : ℕ → Target),
        HasSum (atoms φ y) (D.comp A) → Moment (size φ y) (1/3) →
          25*25 < (43/5 : ℝ)^3 ∧ (43/5)^3 < magnitude (1/3) (size φ y) :=
  ⟨_,_,source_small,target_small,fun _ _ hs hm => ⟨by norm_num,output_cost hs hm⟩⟩

end CondensedAnalytic.LiquidTheory.Price
