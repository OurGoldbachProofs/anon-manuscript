import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

/-- The tangent chart excludes precisely the missing half-turn. -/
theorem tangent_identity (x n c : ℝ) (hx : Real.cos x ≠ 0) :
    n * (1 - Real.cos (2*x)) + c * Real.sin (2*x) =
      2 * Real.tan x * (n * Real.tan x + c) / (1 + Real.tan x ^ 2) := by
  rw [Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  apply (eq_div_iff (by positivity : 1 + (Real.sin x / Real.cos x) ^ 2 ≠ 0)).mpr
  field_simp
  linear_combination (2*n*(1-Real.cos x ^ 2) + 2*c*Real.sin x*Real.cos x - 2*n) *
    Real.sin_sq_add_cos_sq x

theorem negative_wedge {n z c : ℝ} (hn : 0 < n) (hc : 0 < c) :
    2 * z * (n * z + c) / (1 + z ^ 2) < 0 ↔ -c / n < z ∧ z < 0 := by
  rw [div_lt_iff₀ (by positivity), zero_mul, mul_neg_iff, div_lt_iff₀ hn]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · have hz : 0 < z := by linarith
      linarith [mul_pos hn hz]
    · constructor <;> linarith
  · rintro ⟨h, h'⟩
    right
    constructor <;> linarith

theorem wall_iff {x n c : ℝ} (hn : 0 < n) (hc : 0 < c) (hx : Real.cos x ≠ 0) :
    n * (1 - Real.cos (2*x)) + c * Real.sin (2*x) < 0 ↔
      -c / n < Real.tan x ∧ Real.tan x < 0 := by
  rw [tangent_identity x n c hx, negative_wedge hn hc]

/-- A lower jet with a negative coefficient creates an actual interval
of negative values. Here j+r is the vanishing order of the leading term. -/
theorem jet_wedge {z n a b F G : ℝ} {j r k : ℕ}
    (hz : 0 < z) (hn : 0 < n)
    (lead : F ≤ a * z ^ (j+r)) (lower : G ≤ -(b * z ^ j))
    (inside : n ^ k * a * z ^ r < b) : n ^ k * F + G < 0 := by
  have hh := mul_le_mul_of_nonneg_left lead (pow_pos hn k).le
  rw [pow_add] at hh
  linarith only [hh, lower, mul_lt_mul_of_pos_right inside (pow_pos hz j)]

/-- If the negative part is bounded by a fixed multiple of the leading
jet, then the shrinking perturbation preserves a definite fraction. -/
theorem balanced_jet {n a F G : ℝ} {k : ℕ} (hn : 0 < n) (hf : 0 < F)
    (bound : -(a * F) ≤ G) (gap : 2 * a < n ^ k) :
    n ^ k * F / 2 < n ^ k * F + G ∧ 0 < n ^ k * F + G := by
  have h := mul_lt_mul_of_pos_right gap hf
  constructor <;> linarith [mul_pos (pow_pos hn k) hf]

/-- Raising the threshold to the integer t avoids rounding an irrational power. -/
noncomputable def bakerLimit (c₀ c₁ c₂ : ℝ) (r t : ℕ) : ℕ :=
  ⌈(c₂ / (c₁ * c₀ ^ r)) ^ t⌉₊

theorem gap_growth {n B γ : ℝ} (hn : 1 ≤ n) {t : ℕ}
    (gap : 1 ≤ γ * t) (large : B ^ t < n) : B < n ^ γ := by
  apply lt_of_pow_lt_pow_left₀ t (Real.rpow_nonneg (by linarith) _)
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ n)]
  exact large.trans_le (by simpa using Real.rpow_le_rpow_of_exponent_le hn gap)

/-- Baker separation is a single local input. r is the difference of jet orders. -/
theorem baker_gain {n z κ c₀ c₁ c₂ : ℝ} {r k t : ℕ}
    (hn : 1 ≤ n) (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (sep : c₀ * n ^ (-κ) ≤ |z|)
    (gap : 1 ≤ ((k : ℝ) - κ * r) * t) (large : (bakerLimit c₀ c₁ c₂ r t : ℝ) < n) :
    c₂ < n ^ k * c₁ * |z| ^ r := by
  have hp : 0 < n := by linarith
  have hg := gap_growth hn gap ((Nat.le_ceil _).trans_lt large :
    (c₂ / (c₁ * c₀ ^ r)) ^ t < n)
  rw [div_lt_iff₀ (by positivity), sub_eq_add_neg, Real.rpow_add hp,
    Real.rpow_natCast, ← neg_mul, Real.rpow_mul_natCast hp.le] at hg
  calc
    c₂ < n ^ k * c₁ * (c₀ * n ^ (-κ)) ^ r := by rw [mul_pow]; linarith only [hg]
    _ ≤ n ^ k * c₁ * |z| ^ r := by gcongr

theorem baker_domination {n z κ c₀ c₁ c₂ F G : ℝ} {m j k d t : ℕ}
    (hn : 1 ≤ n) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hj : j ≤ 2*m) (hk : k ≤ d)
    (sep : c₀ * n ^ (-κ) ≤ |z|)
    (lead : c₁ * |z| ^ (2*m) ≤ F) (lower : |G| ≤ c₂ * |z| ^ j)
    (gap : 1 ≤ ((k : ℝ) - κ * (↑(2*m-j) : ℝ)) * t)
    (large : (bakerLimit c₀ c₁ c₂ (2*m-j) t : ℝ) < n) :
    0 < n ^ d * F + n ^ (d-k) * G := by
  have hp : 0 < n := by linarith
  have hz := lt_of_lt_of_le (mul_pos h₀ (Real.rpow_pos_of_pos hp _)) sep
  have g := mul_lt_mul_of_pos_right (baker_gain hn h₀ h₁ sep gap large) (pow_pos hz j)
  rw [mul_assoc (n ^ k * c₁), ← pow_add, Nat.sub_add_cancel hj] at g
  have h : 0 < n ^ k * F + G := by
    linarith only [g, lower, neg_le_abs G, mul_le_mul_of_nonneg_left lead (pow_pos hp k).le]
  have e : n ^ d = n ^ (d-k) * n ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [e, mul_assoc, ← mul_add]
  exact mul_pos (pow_pos hp _) h

theorem choose_gap {γ : ℝ} (h : 0 < γ) : 1 ≤ γ * (⌈1 / γ⌉₊ : ℝ) := by
  rw [mul_comm, ← div_le_iff₀ h]
  exact Nat.le_ceil _

/-- Margin for a finite collection of jets sharing the leading term. -/
theorem many_jets {I : Type*} (s : Finset I) (R w : I → ℝ) {F : ℝ}
    (pos : 0 < F) (budget : ∑ i ∈ s, w i ≤ 1 / 2)
    (each : ∀ i ∈ s, |R i| ≤ w i * F) :
    0 < F + ∑ i ∈ s, R i := by
  have h := (Finset.abs_sum_le_sum_abs R s).trans (Finset.sum_le_sum each)
  rw [← Finset.sum_mul] at h
  linarith only [h, neg_le_abs (∑ i ∈ s, R i), mul_le_mul_of_nonneg_right budget pos.le, pos]

#print axioms tangent_identity
#print axioms negative_wedge
#print axioms wall_iff
#print axioms jet_wedge
#print axioms balanced_jet
#print axioms gap_growth
#print axioms baker_gain
#print axioms baker_domination
#print axioms choose_gap
#print axioms many_jets

end GeneralSkolemPositivity
