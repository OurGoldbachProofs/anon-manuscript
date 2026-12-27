import Mathlib
import EffectiveHallPillaiAndIntegralCurves.PillaiBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.ProductEstimates

theorem threeTerms (x d : ℕ) : d^2+x*(x+2*d) = (x+d)^2 := by ring

theorem shared {x d i j p : ℕ} (pr : p.Prime) (cop : x.Coprime d)
    (lt : i < j) (left : p ∣ x+i*d) (right : p ∣ x+j*d) : p ∣ j-i ∧ p ≤ j-i := by
  have delta := Nat.dvd_sub right left
  rw [Nat.add_sub_add_left, ← Nat.sub_mul] at delta
  rcases pr.dvd_mul.mp delta with h | h
  · exact ⟨h, Nat.le_of_dvd (by omega) h⟩
  · have a := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h i)).mpr left
    have b := Nat.dvd_gcd a h
    rw [cop.gcd_eq_one] at b
    exact (pr.not_dvd_one b).elim

/-- Number of hits beyond the first is bounded by the factorial valuation.
Only one extra factor per small prime is charged. -/
theorem smallPrime {hits v f l : ℕ} (hl : 1 ≤ l) (hv : hits ≤ v)
    (hf : hits ≤ f+1) : l*hits ≤ v + (l-1)*f + l := by
  have h := Nat.mul_le_mul_left (l-1) hf
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  subst l
  simp only [Nat.succ_sub_one] at *
  nlinarith

theorem singlePrime {v l : ℕ} (hv : 0 < v) (hl : l ∣ v) : l ≤ v :=
  Nat.le_of_dvd hv hl

theorem fixedStep {X D t : ℝ} (hx : 0 ≤ X) (hd : 0 ≤ D) (ht : t ≤ 1/2)
    (abc : 2*X ≤ (1+1/6)*(D+3*t*(X+Real.log 2))) :
    X ≤ 5*D+7*Real.log 2 := by
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  linarith [mul_le_mul_of_nonneg_right ht (add_nonneg hx h.le)]

theorem varyingStep {k t H U : ℝ} (hh : 0 ≤ H)
    (margin : 1/4 ≤ k-2-k*t) (count : (k-2-1/8)*H ≤ k*t*H+U) :
    H ≤ 8*U := by
  linarith [mul_le_mul_of_nonneg_right margin hh]

theorem margin {k l : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l)
    (h : 5 ≤ k ∨ (4 ≤ k ∧ 3 ≤ l) ∨ 4 ≤ l) :
    1/4 ≤ (k:ℝ)-2-(k:ℝ)*(l:ℝ)⁻¹ := by
  have hn : (3:ℝ) ≤ k := by exact_mod_cast hk
  rcases h with h₁ | ⟨h₂,h₃⟩ | h₄
  · have r : (5:ℝ) ≤ k := by exact_mod_cast h₁
    have w := PillaiBounds.invBound (by decide : 0 < 2) hl
    norm_num at w
    nlinarith
  · have r : (4:ℝ) ≤ k := by exact_mod_cast h₂
    have w := PillaiBounds.invBound (by decide : 0 < 3) h₃
    norm_num at w
    nlinarith
  · have w := PillaiBounds.invBound (by decide : 0 < 4) h₄
    norm_num at w
    nlinarith

/-- H is log of the largest term and J is log of the length. -/
theorem longBlock {H J t R C U : ℝ} (hj : J ≤ H) (ht : t ≤ 1/2)
    (lower : 4/5*H ≤ R+C) (upper : R ≤ t*H+(1-t)*J+U) :
    H ≤ 5/3*J + 10/3*(C+U) := by
  linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hj)]

theorem largeLength {H J t R C U : ℝ} (hj : J ≤ H) (ht : t ≤ 1/2)
    (lower : 4/5*H ≤ R+C) (upper : R ≤ t*H+(1-t)*J+U)
    (length : 40*(C+U) ≤ J) : H ≤ 7/4*J := by
  linarith [longBlock hj ht lower upper]

theorem uniqueLarge {p M a b : ℕ} (hp : M < 2*p) (ha : 0 < a) (hb : 0 < b)
    (ua : a ≤ M) (ub : b ≤ M) (da : p ∣ a) (db : p ∣ b) : a = b := by
  have unique : ∀ n, 0 < n → n ≤ M → p ∣ n → n = p := by
    rintro n h₁ h₂ ⟨s, rfl⟩
    have h₃ : s < 2 := Nat.lt_of_mul_lt_mul_left (show p*s < p*2 by linarith)
    interval_cases s
    · simp at h₁
    · simp
  exact (unique a ha ua da).trans (unique b hb ub db).symm

end EffectiveHallPillaiAndIntegralCurves.ProductEstimates

#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.threeTerms
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.shared
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.smallPrime
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.singlePrime
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.fixedStep
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.varyingStep
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.margin
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.longBlock
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.largeLength
#print axioms EffectiveHallPillaiAndIntegralCurves.ProductEstimates.uniqueLarge
