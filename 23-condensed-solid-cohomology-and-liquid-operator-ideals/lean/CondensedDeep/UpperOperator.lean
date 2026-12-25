import CondensedDeep.UpperMatrix

/-! The finite-to-countable transfer, parameterized by a matrix bound.
Adapted from CondensedAnalytic.OperatorIdeals.C1Finite and C1Limit. -/

noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal
open CondensedAnalytic.LiquidTheory.Spectrum Filter
open scoped Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}
  {φ : ℕ → E →L[ℝ] ℝ} {s : ℕ → F} {ψ : ℕ → F →L[ℝ] ℝ} {t : ℕ → G}

def MatrixPrice (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (R : ℝ) :=
  ∀ {u v : ℕ → ℝ} {φ : ℕ → E →L[ℝ] ℝ} {z : ℕ → G} {C : ℕ → ℕ → ℝ},
    (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) → (∀ i, ‖φ i‖ ≤ 1) → (∀ j, ‖z j‖ ≤ v j) →
    (∀ i, ∀ j, |C i j| ≤ u i) → ∀ s t : Finset ℕ,
    Fits (block φ C z s t) (R * credit u s * credit v t)

lemma finite_comp {R : ℝ} (h : MatrixPrice E G R)
     (φ : ℕ → E →L[ℝ] ℝ) (s : ℕ → F) (ψ : ℕ → F →L[ℝ] ℝ)
    (t : ℕ → G) (I J : Finset ℕ) :
    Fits ((CondensedAnalytic.LiquidTheory.Approx.partialSum ψ t J).comp (CondensedAnalytic.LiquidTheory.Approx.partialSum φ s I))
      (R * credit (size φ s) I * credit (size ψ t) J) := by
  rw [factored]
  refine h (size_nn φ s) (size_nn ψ t) (fun i => normalized_le _) ?_ ?_ _ _
  · intro j
    simp only [size,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),le_refl]
  intro i j
  rw [factor,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Real.norm_eq_abs]
  exact ((normalized (ψ j)).le_opNorm (s i)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (normalized_le _))

variable [CompleteSpace F] [CompleteSpace G]

lemma lift_to_countable {R : ℝ} (hR : 0 < R) (h : MatrixPrice E G R)
     (hf : HasSum (atoms φ s) A) (hg : HasSum (atoms ψ t) D)
    (hs : Moment (size φ s) (1/2)) (ht : Moment (size ψ t) (1/2)) :
    nu (D.comp A) (1/3) ≤ R^3 * magnitude (1/2) (size φ s) * magnitude (1/2) (size ψ t) := by
  let P := capacity (size φ s)
  let Q := capacity (size ψ t)
  let X I := capacity (size φ (eraseOn I s))
  let Y I := capacity (size ψ (eraseOn I t))
  have h₁ : Tendsto X atTop (𝓝 0) := tail_limit hs
  have h₂ : Tendsto Y atTop (𝓝 0) := tail_limit ht
  have hl := ((tendsto_const_nhds (x := R * P * Q) |>.add
    (h₂.const_mul (K*P))).add ((h₁.const_mul K).mul_const Q)).pow 3
  rw [mul_zero,mul_zero,zero_mul,add_zero,add_zero,mul_pow,mul_pow] at hl
  rw [← capacity_cube,← capacity_cube]
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun I => ?_
  let D₀ := CondensedAnalytic.LiquidTheory.Approx.partialSum ψ t I
  let A₀ := CondensedAnalytic.LiquidTheory.Approx.partialSum φ s I
  have hp : 0 ≤ P := potential_nn _
  have h₃ : Fits (D₀.comp A₀) (R * P * Q) :=
    (finite_comp h φ s ψ t I I).mono (mul_le_mul
      (mul_le_mul_of_nonneg_left (credit_le hs I) hR.le)
      (credit_le ht I) (credit_nn _ _) (mul_nonneg hR.le hp))
  have h₄ := coarse hf (erase_sum hg I) hs (tail_moment ht I)
  have h₅ := coarse (erase_sum hf I) (keep_sum ψ t I) (tail_moment hs I) (keep_mass ψ t I).1
  rw [(keep_mass ψ t I).2] at h₅
  have hk : 0 ≤ K := root_nn (by norm_num)
  have h₆ := (h₃.add h₄).add (h₅.mono (mul_le_mul_of_nonneg_left (credit_le ht I)
    (mul_nonneg hk (potential_nn _))))
  have he : D₀.comp A₀ + (D-D₀).comp A + D₀.comp (A-A₀) = D.comp A := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
    abel
  rw [← he]
  exact h₆.price

theorem composition_upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ (27/16)*discount^3 * nu A (1/2) * nu D (1/2) := by
  rw [← target_cube]
  have h : 0 ≤ target^3 := pow_nonneg target_pos.le _
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf hd (mul_nonneg h (le_csInf ha (prices_nn _ _)))
  rintro _ ⟨ψ,t,hg,ht,rfl⟩
  rw [mul_right_comm]
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf ha (mul_nonneg h (magnitude_nn _ (size_nn _ _)))
  rintro _ ⟨φ,s,hf,hs,rfl⟩
  rw [mul_right_comm]
  exact lift_to_countable target_pos (fun {_ _ _ _ _} hu hv hφ hz hC s t => matrix_bound hu hv hφ hz hC s t) hf hg hs ht

theorem composition_ratio (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (h : 0 < nu A (1/2) * nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2) * nu D (1/2)) ≤ (27/16)*discount^3 := by
  rw [div_le_iff₀ h,← mul_assoc]
  exact composition_upper ha hd

theorem strict_price : (27/16)*discount^3 < 168748/100000 := by norm_num [discount]

end CondensedDeep
