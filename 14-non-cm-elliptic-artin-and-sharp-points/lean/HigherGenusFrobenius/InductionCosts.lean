import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.InductionCosts

/-- Parseval and the degree sum are separated from the class-function estimate. -/
theorem fourier_cost {ι : Type} (s : Finset ι) (c d : ι → ℝ) (mass order : ℝ)
    (hp : (∑ i ∈ s, c i ^ 2) = mass)
    (hd : (∑ i ∈ s, d i ^ 2) = order) :
    (∑ i ∈ s, |c i| * d i)^2 ≤ mass * order := by
  simpa only [sq_abs, hp, hd] using Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |c i|) d

theorem character_error {ι : Type} (s : Finset ι) (c e d : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, |e i| ≤ d i * B) :
    |∑ i ∈ s, c i * e i| ≤ (∑ i ∈ s, |c i| * d i) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem coset_fourier {G : Type} [Group G] [Fintype G] (χ : G →* ℂ)
    (a : G) : (∑ x : G, χ (a*x)) = χ a * ∑ x : G, χ x := by
  simp only [map_mul, Finset.mul_sum]

theorem character_vanishes {G : Type} [Group G] [Fintype G]
    (χ : G →* ℂ) (a : G) (ha : χ a ≠ 1) : (∑ x : G, χ x) = 0 := by
  have h := coset_fourier χ a
  change (∑ x, χ ((Equiv.mulLeft a) x)) = _ at h
  rw [Equiv.sum_comp (Equiv.mulLeft a) χ] at h
  exact (mul_eq_zero.mp (show (χ a - 1) * (∑ x : G, χ x) = 0 by
    rw [sub_mul, one_mul, ← h, sub_self])).resolve_left (sub_ne_zero.mpr ha)

def saving (cost codim : ℚ) : ℚ := codim / (2*(cost+codim))

def scale (cost codim : ℚ) : ℚ := 1 / (2*(cost+codim))

theorem balance (b c : ℚ) (hb : 0 ≤ b) (hc : 0 < c) :
    1 - c * scale b c = 1/2 + b * scale b c ∧
    1 - c * scale b c = 1 - saving b c ∧
    -1 + 2*c * scale b c = -(2*b * scale b c) := by
  unfold scale saving
  have hn : b+c ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  constructor
  · ring
  · field_simp
    ring

theorem optimal_scale (b c t s : ℚ) (hb : 0 ≤ b) (hc : 0 < c)
    (hm : s ≤ c*t) (he : s ≤ 1/2-b*t) : s ≤ saving b c := by
  unfold saving
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm hb, mul_le_mul_of_nonneg_left he hc.le]

theorem trace_balance (g : ℚ) (hg : 1 ≤ g) :
    saving (g^2+g/2) 1 = 1/(2*g^2+g+2) ∧
    saving (g^2+(g-1)/2) 1 = 1/(2*g^2+g+1) ∧
    saving (g^2) g = 1/(2*g+2) ∧
    saving (2*g^2) g = 1/(4*g+2) := by
  have h : 0 < g := by linarith
  unfold saving
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · field_simp
  · field_simp
    ring

theorem twin_balance (u v : ℚ) :
    saving (u^2+v^2+(u+v-1)/2) 1 = 1/(2*u^2+2*v^2+u+v+1) := by
  unfold saving
  ring

theorem special_costs :
    saving 4 1 = 1/10 ∧ saving 2 1 = 1/6 ∧
    saving 1 1 = 1/4 ∧ saving (3/2) 1 = 1/5 ∧
    saving 1 1 > saving (3/2) 1 := by
  norm_num [saving]

theorem all_pairs_log (b c : ℚ) (hb : 0 ≤ b) (hc : 0 < c) :
    1 - 2 * saving b c = b/(b+c) := by
  have hn : b+c ≠ 0 := by linarith
  unfold saving
  field_simp
  ring

/-- An upper envelope for a finite union of induced classes. -/
theorem finite_cover {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (f : κ → ι → ℝ) (b : κ → ℝ)
    (h : ∀ i ∈ s, w i ≤ ∑ j ∈ t, f j i)
    (e : ∀ j ∈ t, (∑ i ∈ s, f j i) ≤ b j) :
    (∑ i ∈ s, w i) ≤ ∑ j ∈ t, b j := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum e

end HigherGenusFrobenius.InductionCosts
