import EffectiveZeroSpacingAndShortPrimes.ZeroSpacingInterfaces
import EffectiveZeroSpacingAndShortPrimes.TriangleTransform

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

noncomputable def diagonal (s : Finset ℝ) (m : ℝ → ℕ) : ℝ :=
  ∑ x ∈ s, (m x : ℝ)^2

noncomputable def simpleCount (s : Finset ℝ) (m : ℝ → ℕ) : ℝ :=
  ∑ x ∈ s, if m x = 1 then (1 : ℝ) else 0

theorem diagonal_lower (s : Finset ℝ) (m : ℝ → ℕ) :
    2 * totalZeros s m - simpleCount s m ≤ diagonal s m := by
  unfold totalZeros simpleCount diagonal
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  split
  · rename_i h; norm_num [h]
  · rename_i h
    rcases (show m x = 0 ∨ 2 ≤ m x by omega) with z | t
    · norm_num [z]
    have hh : 2 ≤ (m x : ℝ) := by exact_mod_cast t
    nlinarith

theorem diagonal_upper (s : Finset ℝ) (m : ℝ → ℕ) (scale : ℝ)
    (h : ℝ → ℝ) (hp : ∀ t, 0 ≤ h t) :
    h 0 * diagonal s m ≤ pairEnergy s m scale h := by
  unfold pairEnergy diagonal
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  calc
    _ = (m x : ℝ) * m x * (4 / (4 + (x - x)^2)) * h (scale * (x - x)) := by
      norm_num; ring
    _ ≤ _ := Finset.single_le_sum (f := fun y : ℝ =>
      (m x : ℝ) * m y * (4 / (4 + (x - y)^2)) * h (scale * (x - y)))
      (fun y _ => mul_nonneg (by positivity) (hp _)) hx

theorem general_simple_bound (s : Finset ℝ) (m : ℝ → ℕ) (scale B : ℝ)
    (h : ℝ → ℝ) (hp : ∀ t, 0 ≤ h t) (hz : 0 < h 0)
    (hb : pairEnergy s m scale h ≤ B * totalZeros s m) :
    diagonal s m ≤ B / h 0 * totalZeros s m ∧
    (2 - B / h 0) * totalZeros s m ≤ simpleCount s m := by
  have e := (diagonal_upper s m scale h hp).trans hb
  have d : diagonal s m ≤ B / h 0 * totalZeros s m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz, mul_comm]
    exact e
  exact ⟨d, by linarith [diagonal_lower s m]⟩

noncomputable def triangleProfile (x : ℝ) : ℝ := 1 - |x|

theorem triangle_transform (θ x : ℝ) :
    profileTransform θ triangleProfile x =
      θ * Real.sinc (Real.pi * θ * x) ^ 2 := by
  unfold profileTransform
  have t : ∀ u, (triangleProfile u : ℂ) = tent u := by
    intro u; simp [triangleProfile, tent]
  simp_rw [t]
  rw [tent_fourier, show 2 * Real.pi * θ * x = 2 * (Real.pi * θ * x) by ring,
    tent_sinc, Complex.ofReal_re]

theorem triangle_first_moment :
    (∫ x in (0 : ℝ)..1, x * triangleProfile x) = 1 / 6 := by
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y => y^2 / 2 - y^3 / 3) (x * triangleProfile x) x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [triangleProfile, abs_of_nonneg hx.1]
    have h := hasDerivAt_id' x
    convert ((h.pow 2).div_const 2).sub ((h.pow 3).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by unfold triangleProfile; fun_prop) _ _)]
  norm_num

noncomputable def diagonalFactor (θ κ : ℝ) : ℝ := 1 / θ + κ * θ / 3

theorem triangle_zeros (s : ℕ → Finset ℝ) (m : ℝ → ℕ) (scale : ℕ → ℝ)
    (θ κ : ℝ) (hθ : 0 < θ) (h : MontgomeryPairing s m scale θ κ triangleProfile)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in Filter.atTop, diagonal (s n) m ≤ (diagonalFactor θ κ + ε) * totalZeros (s n) m ∧
      (2 - (diagonalFactor θ κ + ε)) * totalZeros (s n) m ≤ simpleCount (s n) m := by
  filter_upwards [h (θ * ε) (by positivity)] with n hn
  have hh : profileTransform θ triangleProfile 0 = θ := by simp [triangle_transform]
  have ht : (spectralCost θ κ triangleProfile + θ * ε) /
      profileTransform θ triangleProfile 0 = diagonalFactor θ κ + ε := by
    rw [hh, spectralCost, triangle_first_moment, diagonalFactor]
    simp only [triangleProfile, abs_zero, sub_zero]
    field_simp
    ring
  rw [← ht]
  apply general_simple_bound _ _ (scale n)
  · intro t; rw [triangle_transform]; positivity
  · rwa [hh]
  · linarith [le_trans (le_abs_self _) hn]

theorem two_thirds (s : ℕ → Finset ℝ) (m : ℝ → ℕ) (scale : ℕ → ℝ)
    (h : MontgomeryPairing s m scale 1 1 triangleProfile) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in Filter.atTop, diagonal (s n) m ≤ (4 / 3 + ε) * totalZeros (s n) m ∧
      (2 / 3 - ε) * totalZeros (s n) m ≤ simpleCount (s n) m := by
  filter_upwards [triangle_zeros s m scale 1 1 zero_lt_one h ε he] with n hn
  unfold diagonalFactor at hn
  constructor <;> linarith [hn.1, hn.2]

theorem higher_degree (d : ℝ) (hd : 2 ≤ d) :
    diagonalFactor (1 / d) 1 = d + 1 / (3 * d) ∧
      2 - diagonalFactor (1 / d) 1 < 0 := by
  have hp : 0 < d := by linarith
  have h : diagonalFactor (1 / d) 1 = d + 1 / (3 * d) := by
    unfold diagonalFactor
    field_simp
  exact ⟨h, by rw [h]; linarith [show 0 < 1 / (3 * d) by positivity]⟩

end EffectiveZeroSpacingAndShortPrimes
