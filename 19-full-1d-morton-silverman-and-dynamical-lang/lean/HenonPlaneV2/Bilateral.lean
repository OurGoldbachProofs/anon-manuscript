import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ShiftDynamics

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
variable {A B R : ℝ} {d : ℕ}

/-- B is one at finite places and two at archimedean places. -/
def SumBound (B : ℝ) : Prop := ∀ x y : K, v (x + y) ≤ B * max (v x) (v y)

theorem finiteBound (h : IsNonarchimedean v) : SumBound v 1 := by
  intro x y
  rw [one_mul]
  exact h _ _

theorem infiniteBound : SumBound v 2 := by
  intro x y
  exact (v.add_le _ _).trans (by
    linarith only [le_max_left (v x) (v y), le_max_right (v x) (v y)])

theorem leading {x e : K} (hb : SumBound v B) (h : B * v e < v x ^ d) :
    v x ^ d ≤ B * v (x ^ d + e) := by
  have hz := hb (x ^ d + e) (-e)
  rw [add_neg_cancel_right, v.map_neg, v.map_pow] at hz
  have hB : 0 ≤ B := by
    have h₁ := hb 1 0
    simp [v.map_one, v.map_zero] at h₁
    linarith only [h₁]
  rw [mul_max_of_nonneg _ _ hB] at hz
  exact (le_max_iff.mp hz).resolve_right (not_le.mpr h)

theorem lowerTerms (hB : 1 ≤ B) (hA : 1 ≤ A) (hd : 2 ≤ d)
    (hR : B ^ 2 * A ^ 2 < R) : B ^ 2 * A ^ 2 * R < R ^ d := by
  have hr : 1 ≤ R := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB)
    (one_le_pow₀ hA)).trans hR.le
  have hr' : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have h₀ : B ^ 2 * A ^ 2 * R < R * R := mul_lt_mul_of_pos_right hR hr'
  rw [← sq] at h₀
  exact h₀.trans_le (pow_le_pow_right₀ hr hd)

/-- Expose the triangular reverse step. In normalized variables a,b are
the two multipliers and c is the coefficient of the new middle variable.
The three errors contain only terms already known at the current triple. -/
theorem bilateral {x y z u w t a b c ex ey ez : K}
    (hb : SumBound v B) (hB : 1 ≤ B) (hA : 1 ≤ A)
    (ha : v a ≤ A) (hb' : v b ≤ A) (hc : v c ≤ A)
    (hx : x ^ d + ex = a * u - c * w) (hy : y ^ d + ey = b * w)
    (hz : z ^ d + ez = t)
    (he : B * max (max (v ex) (v ey)) (v ez) < R ^ d) :
    (v z = R → R ^ d ≤ B * v t) ∧
    (max (v x) (v y) = R → R ^ d ≤ B ^ 2 * A * max (v u) (v w)) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  rw [mul_max_of_nonneg _ _ hB₀, mul_max_of_nonneg _ _ hB₀] at he
  obtain ⟨hexy, hez⟩ := max_lt_iff.mp he
  obtain ⟨hex, hey⟩ := max_lt_iff.mp hexy
  have hM : 0 ≤ max (v u) (v w) := (v.nonneg _).trans (le_max_left _ _)
  have h₁ : v (a * u) ≤ A * max (v u) (v w) := by
    rw [v.map_mul]
    exact mul_le_mul ha (le_max_left _ _) (v.nonneg _) hA₀
  have h₂ {q : K} (hq : v q ≤ A) : v (q * w) ≤ A * max (v u) (v w) := by
    rw [v.map_mul]
    exact mul_le_mul hq (le_max_right _ _) (v.nonneg _) hA₀
  constructor
  · intro h
    rw [← h] at hez ⊢
    rw [← hz]
    exact leading v hb hez
  · intro h
    rw [← h] at hex hey ⊢
    rw [sq, mul_assoc, mul_assoc]
    rcases le_total (v y) (v x) with hxy | hxy
    · rw [max_eq_left hxy] at hex ⊢
      apply (leading v hb hex).trans
      rw [hx, sub_eq_add_neg]
      refine mul_le_mul_of_nonneg_left ((hb _ _).trans ?_) hB₀
      rw [v.map_neg]
      exact mul_le_mul_of_nonneg_left (max_le h₁ (h₂ hc)) hB₀
    · rw [max_eq_right hxy] at hey ⊢
      apply (leading v hb hey).trans
      rw [hy]
      exact mul_le_mul_of_nonneg_left ((h₂ hb').trans
        (le_mul_of_one_le_left (mul_nonneg hA₀ hM) hB)) hB₀

theorem grows (hB : 1 ≤ B) (hA : 1 ≤ A) (hd : 2 ≤ d)
    (hR : B ^ 2 * A ^ 2 < R) {Y : ℝ} (hy : R ^ d ≤ B ^ 2 * A * Y) : R < Y := by
  have hp : 0 < B ^ 2 * A := mul_pos (pow_pos (zero_lt_one.trans_le hB) _)
    (zero_lt_one.trans_le hA)
  have hr : 0 < R := lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  apply lt_of_mul_lt_mul_left _ hp.le
  have h := (lowerTerms hB hA hd hR).trans_le hy
  refine lt_of_le_of_lt ?_ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hA) hA)
    (sq_nonneg B)) hr.le

theorem boundedOrbit {M : ℝ} (X : ℤ → ℝ) (hM : 1 < M)
    (hX : ∀ i, X i ≤ M)
    (hstep : ∀ i, 1 < X i → X i ^ 2 ≤ max (X (i+1)) (max (X (i-1)) (X (i-2))))
    {j : ℤ} (hj : M < X j ^ 2) (hj' : 0 ≤ X j) : False := by
  have h : 1 < X j := by nlinarith only [hM, hj, hj']
  exact (not_le.mpr hj) ((hstep j h).trans (max_le (hX _) (max_le (hX _) (hX _))))

#print axioms finiteBound
#print axioms infiniteBound
#print axioms leading
#print axioms lowerTerms
#print axioms bilateral
#print axioms grows
#print axioms boundedOrbit
end ShiftDynamics
