import EffectiveZeroSpacingAndShortPrimes.AlternativeHypothesis
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

theorem multiplicity_profile (a b : ℕ) :
    2 * (a + 2*b) - a = a + 4*b ∧ (a + 4*b) + a = 2 * (a + 2*b) := by
  omega

theorem two_thirds_equality (n : ℕ) (hn : 0 < n) :
    let a := (4 * n : ℝ)
    let b := (n : ℝ)
    (a + 4*b)/(a + 2*b) = 4/3 ∧ a/(a + 2*b) = 2/3 := by
  dsimp
  constructor <;> field_simp <;> ring

theorem general_profile (r N : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (hn : 0 < N) :
    let a := r*N
    let b := (1-r)*N/2
    0 ≤ a ∧ 0 ≤ b ∧ a + 2*b = N ∧ (a + 4*b)/N = 2-r := by
  have h := sub_nonneg.mpr hu
  dsimp
  refine ⟨by positivity, by positivity, by ring, ?_⟩
  field_simp
  ring

noncomputable def alignedHeight (M j : ℕ) : ℝ :=
  (Real.pi / 2 + ((M + j : ℕ) : ℝ) * (2 * Real.pi)) / M

noncomputable def realTerm (L γ : ℝ) :=
  (Real.cos (γ * L) / 2 + γ * Real.sin (γ * L)) / ((1/2)^2 + γ^2)

theorem phase_alignment (M j : ℕ) (hm : 0 < M) (hj : j < M) :
    1 / 20 ≤ realTerm M (alignedHeight M j) := by
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hj' : (j : ℝ) < M := by exact_mod_cast hj
  have e : alignedHeight M j * M =
      Real.pi / 2 + ((M+j : ℕ) : ℝ) * (2*Real.pi) := by
    rw [alignedHeight, div_mul_cancel₀ _ (by positivity)]
  have hlo : 1 ≤ alignedHeight M j := by
    unfold alignedHeight
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_gt_three, show 0 ≤ (j : ℝ)*Real.pi by positivity]
  have hhi : alignedHeight M j ≤ 16 := by
    unfold alignedHeight
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_lt_d2, mul_lt_mul_of_pos_right hj' Real.pi_pos]
  rw [realTerm, e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two, le_div_iff₀ (by positivity)]
  nlinarith

theorem triangle_wall (x : ℝ) (M : ℕ) (hm : 0 < M) (h : Real.log x = M) :
    Real.sqrt x * Real.log x / 20 ≤
      Real.sqrt x * ∑ j ∈ Finset.range M, realTerm (Real.log x) (alignedHeight M j) := by
  rw [h, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have a := Finset.sum_le_sum (s := Finset.range M) (fun j hj =>
    phase_alignment M j hm (Finset.mem_range.mp hj))
  simpa [div_eq_mul_inv] using a

theorem spike_invisible (f : ℝ → ℝ) (hf : ∀ x, 1 ≤ |x| → f x = 0) (A mass : ℝ) :
    A + mass * (f 1 + f (-1)) = A := by
  rw [hf 1 (by norm_num), hf (-1) (by norm_num)]
  ring

theorem model_floor (h : ℝ → ℝ) (r : ℝ) (hr : r ≤ 1 / 2)
    (hn : ∀ x, r ≤ |x| → h x ≤ 0) (k : ℤ) :
    combMass k * h (k / 2) ≤ 0 := by
  rcases lt_or_ge |(k : ℝ) / 2| (1 / 2) with h₁ | h₁
  · rw [no_short_atom k h₁, zero_mul]
  by_cases h₀ : k = 0
  · rw [h₀, comb_origin, zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (comb_positive k h₀).le (hn _ (hr.trans h₁))

end EffectiveZeroSpacingAndShortPrimes
