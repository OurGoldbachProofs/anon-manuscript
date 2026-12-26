import Poisson.WallSigns
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Poisson.BandCharge
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A unit vector pays the unweighted second moment on its band. -/
theorem normalized (w e f : ι → ℝ) (h : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i * (e i)^2 = 1) :
    (∑ i, w i * e i * f i)^2 ≤ ∑ i, w i * (f i)^2 := by
  let r := ∑ i, w i * e i * f i
  have pos : 0 ≤ ∑ i, w i * (f i - r*e i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
  have eq : ∑ i, w i * (f i - r*e i)^2 =
      ∑ i, w i * (f i)^2 - r^2 := by
    calc
      _ = ∑ i, (w i * (f i)^2 - (w i * e i * f i)*(2*r) + w i * (e i)^2*r^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h1]
        change _ - r*(2*r) + 1*r^2 = _
        ring
  rw [eq] at pos
  exact sub_nonneg.mp pos

/-- Both low directions retain their full product norm even on narrow cells. -/
theorem twoDirections (u e : ι → ℝ) (v d : κ → ℝ)
    (hu : ∑ i, u i * (e i)^2 = 1) (hv : ∑ j, v j * (d j)^2 = 1) :
    ∑ i, ∑ j, u i * v j * (e i * d j)^2 = 1 := by
  calc
    _ = ∑ i, ∑ j, (u i * (e i)^2) * (v j * (d j)^2) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp_rw [← mul_sum, hv, mul_one, hu]

theorem lowBudget (u P : ι → ℝ) (v Q : κ → ℝ) (a b L : ℝ)
    (hP : ∑ i, P i = a) (hQ : ∑ j, Q j = b)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∑ i, u i ≤ L) (hv : ∑ j, v j ≤ L) :
    ∑ i, ∑ j, (P i * v j + u i * Q j) ≤ L*(a+b) := by
  simp_rw [sum_add_distrib, ← mul_sum, hQ]
  rw [← sum_mul, ← sum_mul, hP]
  nlinarith only [mul_le_mul_of_nonneg_left hv ha, mul_le_mul_of_nonneg_right hu hb]

/-- Normalization on the high band introduces no power of its length. -/
theorem highBudget (w e k : ι → ℝ) (c X Y : ℝ) (h : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i*(e i)^2 = 1) (hX : ∑ i, w i*(k i)^2 = X)
    (hc : c^2 ≤ Y) :
    c*(∑ i, w i*e i*k i) ≤ (X+Y)/2 := by
  have ht := normalized w e k h h1
  rw [hX] at ht
  nlinarith only [ht, hc, sq_nonneg (c-(∑ i, w i*e i*k i))]

/-- Rational comparisons after clearing the square and fourth roots. -/
theorem discreteNumbers :
    let p : ℚ := (47/100)^2
    p < 1/2 ∧ 4*p*(59/500) < 1/3 ∧ 4*p*(1/128) < 1/50 ∧
    (75*p*(16/25)^2*(59/500))^2*(3/2) < 1 ∧
    (3:ℕ)^17 < 107^4 ∧ (21:ℚ)^2*(50/49)^3 < 22^2 ∧
    (22*p/128)^4*107^2*(9/2) < 1 := by decide +kernel

#print axioms normalized
#print axioms twoDirections
#print axioms lowBudget
#print axioms highBudget
#print axioms discreteNumbers
end Poisson.BandCharge
