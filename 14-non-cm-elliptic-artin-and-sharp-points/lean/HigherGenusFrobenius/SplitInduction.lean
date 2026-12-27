import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.SplitInduction

/-- Averaging over auxiliary levels is valid even if splitting depends on the place. -/
theorem split_average {ι κ : Type} (s : Finset ι) (levels : Finset κ)
    (f : ι → κ → ℝ) (B δ : ℝ) (hd : 0 < δ) (hl : levels.Nonempty)
    (coverage : ∀ p ∈ s, δ * levels.card ≤ ∑ l ∈ levels, f p l)
    (cost : ∀ l ∈ levels, (∑ p ∈ s, f p l) ≤ B) :
    (s.card : ℝ) ≤ B / δ := by
  have h := Finset.sum_le_sum coverage
  rw [Finset.sum_comm] at h
  have e := h.trans (Finset.sum_le_sum cost)
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at e
  have hp : 0 < (levels.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hl
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ hp
  linarith only [e]

theorem torus_induction (index order mass indexCap sizeCap c : ℝ)
    (hi : 0 ≤ index) (hc : 0 ≤ c)
    (fourier : c^2 ≤ mass * order)
    (hs : mass * order ≤ sizeCap^2) (hn : 0 ≤ sizeCap)
    (hb : index ≤ indexCap) :
    index*c ≤ indexCap * sizeCap := by
  have h : c ≤ sizeCap := by nlinarith only [fourier, hs, hn]
  exact mul_le_mul hb h hc (hi.trans hb)

theorem positive_majorant (N d C e v : ℝ) (hn : 0 ≤ N)
    (hm : d ≤ 1) (hv : v ≤ N*d+C*e) (hC : C ≤ 1) (he : 0 ≤ e) : v ≤ N+e := by
  linarith only [hv,mul_le_mul_of_nonneg_left hm hn, mul_le_mul_of_nonneg_right hC he]

theorem optimized_width (x L y : ℝ) (hy : 0 < y) (hL : 0 < L)
    (b r : ℕ) (eq : y^(b+r) * L = x) :
    x^2 / (L*y^r) = x*y^b := by
  rw [pow_add] at eq
  rw [div_eq_iff (by positivity)]
  rw [← eq]
  ring

theorem cycled_index {ι : Type} (primes : Finset ι) (p : ι → ℝ)
    (good : ι → Prop) [DecidablePred good]
    (h : ∀ i ∈ primes, good i ↔ p i = 1) (zero : ∀ i ∈ primes, ¬good i → p i = 0) :
    (∑ i ∈ primes, p i) = ((primes.filter good).card : ℝ) := by
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hg : good i
  · rw [ite_eq_left hg, (h i hi).mp hg]
  · rw [ite_eq_right hg, zero i hi hg]

theorem one_torus_count {F : Type} [Field F] (u v m a : F) (hu : u ≠ 0)
    (hv : v ≠ 0) (h : u + m/u = a) (k : v + m/v = a) :
    u = v ∨ u*v = m := by
  have t : (u-v)*(u*v-m) = 0 := by
    field_simp at h k
    linear_combination v*h - u*k
  simpa only [mul_eq_zero, sub_eq_zero] using t

theorem slope_rigidity (p a h : ℤ) (hp : 0 < p) (ha : p ∣ a)
    (bound : |a| ≤ h*p) :
    ∃ k : ℤ, a = p*k ∧ |k| ≤ h := by
  obtain ⟨k,rfl⟩ := ha
  rw [abs_mul, abs_of_pos hp, mul_comm h p] at bound
  exact ⟨k,rfl,le_of_mul_le_mul_left bound hp⟩

theorem dimension_three (a b c : ℚ) :
    let u := a + 3
    let v := b + 2
    let w := c + 1
    u*v*w*(u^2-v^2)*(u^2-w^2)*(v^2-w^2) =
      (a+3)*(b+2)*(c+1)*(a-b+1)*(a+b+5)*(a-c+2)*(a+c+4)*(b-c+1)*(b+c+3) := by
  dsimp
  rw [sq_sub_sq, sq_sub_sq, sq_sub_sq]
  ring

end HigherGenusFrobenius.SplitInduction
