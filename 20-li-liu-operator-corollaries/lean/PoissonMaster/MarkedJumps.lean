import PoissonMaster.BetaIntegrals

namespace PoissonMaster
open Set Finset MeasureTheory Filter intervalIntegral
noncomputable section
set_option maxHeartbeats 1600000

/-- The two marked-jump equations on the open unit interval. The cumulative
function need not be normalized on this interval. -/
structure MarkedLaw (p : ℚ) where
  hp : 0 < p
  H : ℝ → ℝ
  positive : ∃ s ∈ Ioo (0:ℝ) 1, 0 < H s
  density : ℕ → ℝ → ℝ
  regular : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt H (density 0 s) s
  sizeBias : ∀ s ∈ Ioo (0:ℝ) 1, s*density 0 s = (p:ℝ)*H s
  marked : ∀ j : ℕ, ∀ s ∈ Ioo (0:ℝ) 1,
    density (j+1) s = (p:ℝ)*∑ f ∈ range (j+1), j.choose f *
      ∫ y in (0:ℝ)..s, density f y * (s-y)^(2*(j+1-f)-1)

namespace MarkedLaw
variable {p : ℚ} (D : MarkedLaw p)

def quotient (s : ℝ) := D.H s * s ^ (-(p:ℝ))
def scale := (p:ℝ)*D.quotient (1/2)

theorem derivative (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt D.quotient 0 s := by
  have h := (D.regular s hs).mul
    ((hasDerivAt_id' s).rpow_const (p := -(p:ℝ)) (Or.inl hs.1.ne'))
  rw [Real.rpow_sub_one hs.1.ne'] at h
  have he : D.density 0 s * s ^ (-(p:ℝ)) + D.H s *
      (1*(-(p:ℝ))*(s^(-(p:ℝ))/s)) = 0 := by
    have hn := hs.1.ne'
    field_simp
    linear_combination (s ^ (-(p:ℝ))) * (D.sizeBias s hs)
  rw [he] at h
  exact h

theorem constant (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : D.quotient s = D.quotient (1/2) := by
  refine (convex_Ioo (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun x hx => (D.derivative x hx).differentiableAt.differentiableWithinAt) ?_ hs
      (by norm_num)
  intro x hx
  rw [fderivWithin_of_isOpen isOpen_Ioo hx, (D.derivative x hx).hasFDerivAt.fderiv]
  ext
  simp

theorem scalePositive : 0 < D.scale := by
  obtain ⟨s,hs,h⟩ := D.positive
  rw [scale,← D.constant s hs,quotient]
  have hp := D.hp
  have hx := hs.1
  positivity

theorem initialDensity (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    D.density 0 s = D.scale * s^((p:ℝ)-1) := by
  rw [scale,← D.constant s hs,quotient,Real.rpow_neg hs.1.le,Real.rpow_sub_one hs.1.ne']
  have hn := hs.1.ne'
  have hp := (Real.rpow_pos_of_pos hs.1 (p:ℝ)).ne'
  field_simp
  linarith only [D.sizeBias s hs]

theorem markedIntegral {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (f l : ℕ)
    (h : ∀ y ∈ Ioo (0:ℝ) 1,
      D.density f y = D.scale * moment p f * y^((p:ℝ)+(2*f:ℕ)-1)) :
    (∫ y in (0:ℝ)..s, D.density f y * (s-y)^l) =
      D.scale * moment p f * beta p (2*f) l * s^((p:ℝ)+(2*f:ℕ)+l) := by
  have hp := D.hp
  calc
    _ = D.scale * moment p f * betaIntegral ((p:ℝ)+(2*f:ℕ)) s l := by
      rw [betaIntegral,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with y hy
      rw [uIoc_of_le hs.1.le] at hy
      rw [h y ⟨hy.1,hy.2.trans_lt hs.2⟩,mul_assoc]
    _ = _ := by
      rw [betaIntegralProduct _ _ (by positivity) hs.1.le,betaProduct]
      ring

theorem densityFormula (j : ℕ) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    D.density j s = D.scale * moment p j * s^((p:ℝ)+(2*j:ℕ)-1) := by
  induction j using Nat.strong_induction_on generalizing s with
  | ind j ih =>
    cases j with
    | zero => simpa [moment] using D.initialDensity s hs
    | succ j =>
      rw [D.marked j s hs,moment, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
        Rat.cast_mul,Rat.cast_sum,mul_sum,mul_sum,mul_sum,sum_mul]
      apply sum_congr rfl
      intro f hf
      have hfj := mem_range.mp hf
      rw [D.markedIntegral hs f _ (ih f hfj),dite_eq_left (by omega : f ≤ j)]
      have e : (p:ℝ)+(2*f:ℕ)+((2*(j+1-f)-1:ℕ):ℝ) = (p:ℝ)+(2*(j+1):ℕ)-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2*(j+1-f))]
        push_cast [Nat.cast_sub (by omega : f ≤ j+1)]
        ring
      rw [e]
      push_cast
      ring

def monomial (j i l : ℕ) :=
  ∫ s in (0:ℝ)..1, D.density j s * s^i * (1-s)^l

theorem integrate (j i l : ℕ) :
    D.monomial j i l = D.scale * (moment p j : ℝ) * beta p (i+2*j) l := by
  rw [monomial,← betaBochner p D.hp,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  have hn : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with s hn' hs
  rw [uIoc_of_le zero_le_one] at hs
  rw [D.densityFormula j s ⟨hs.1,lt_of_le_of_ne hs.2 hn'⟩,mul_assoc (D.scale * _),
    ← Real.rpow_natCast s i,← Real.rpow_add hs.1]
  rw [show ((p:ℝ)+(2*j:ℕ)-1+i) = (p:ℝ)+(i+2*j:ℕ)-1 by push_cast; ring]
  ring

end MarkedLaw
end
end PoissonMaster
