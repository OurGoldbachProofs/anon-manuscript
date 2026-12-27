import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.TwistObstructions

/-! Exact arithmetic in the examples with varying fields and polarizations. -/

def legendreJ {K : Type*} [Field K] (n : K) := 256 * (n-1)^3 / (n-2)

theorem legendre_reduction {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (hy : x ≠ 1) :
    256 * (1-x+x^2)^3 / (x^2*(1-x)^2) = legendreJ (x + 1 / x) := by
  have hn : x + 1 / x - 2 ≠ 0 := by
    have he : x + 1 / x - 2 = (x-1)^2 / x := by field_simp; ring
    rw [he]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hy)) hx
  unfold legendreJ
  have : 1 - x ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ this)) hn]
  field_simp
  ring

theorem unbounded_lower {t : ℚ} (ht : 0 < t) :
    256 * t^2 < legendreJ (2+t) := by
  unfold legendreJ
  rw [show 2 + t - 2 = t by ring, lt_div_iff₀ ht]
  have h : 0 < t^2 := by positivity
  linarith only [h, ht]

theorem quadratic_gap {n : ℤ} (hn : 3 ≤ n) :
    (n-1)^2 < n^2 - 4 ∧ n^2 - 4 < n^2 := by
  constructor <;> linarith

theorem no_square {n : ℤ} (hn : 3 ≤ n) (u : ℤ) : u^2 ≠ n^2 - 4 := by
  intro h
  obtain ⟨hlo,hhi⟩ := quadratic_gap hn
  rw [← h] at hlo hhi
  by_cases he : |u| ≤ n-1
  · exact (not_lt_of_ge (by nlinarith [sq_abs u, abs_nonneg u] : u^2 ≤ (n-1)^2)) hlo
  · have hu : n ≤ |u| := by omega
    nlinarith [sq_abs u]

theorem section_fibre (n : ℤ) (hn : 3 ≤ n) :
    -2 + 2*n = 2*(n-1) ∧ 0 < -2 + n ∧ 0 < 1 + n*0 := by omega

theorem complementary_pairs {α : Type*} (pivot : α)
    (s : Set α) : ∃! t : Set α, (t = s ∨ t = sᶜ) ∧ pivot ∉ t := by
  by_cases h : pivot ∈ s
  · refine ⟨sᶜ, ⟨Or.inr rfl, by simpa using h⟩, ?_⟩
    rintro t ⟨rfl | rfl, ht⟩
    · exact (ht h).elim
    · rfl
  · refine ⟨s, ⟨Or.inl rfl, h⟩, ?_⟩
    rintro t ⟨rfl | rfl, ht⟩
    · rfl
    · exact (ht h).elim

end EffectiveShafarevich.TwistObstructions

#print axioms EffectiveShafarevich.TwistObstructions.legendre_reduction
#print axioms EffectiveShafarevich.TwistObstructions.unbounded_lower
#print axioms EffectiveShafarevich.TwistObstructions.quadratic_gap
#print axioms EffectiveShafarevich.TwistObstructions.no_square
#print axioms EffectiveShafarevich.TwistObstructions.section_fibre
#print axioms EffectiveShafarevich.TwistObstructions.complementary_pairs
