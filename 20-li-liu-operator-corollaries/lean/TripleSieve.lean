import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TripleSieve

theorem primeDensity (p : ℝ) :
    p^3-(p-1)^3+(p-1)^2 = 4*p^2-5*p+2 := by ring

theorem badDensity (p : ℝ) :
    p^3-(p-1)^3 = 3*p^2-3*p+1 := by ring

theorem coupledTerms (s t a b : ℂ) :
    s*t = (s-a)*t + a*(t-b) + a*b := by ring

theorem mainTerm (s t a b : ℂ) :
    (s-a)*t + a*(t-b) = s*t-a*b := by ring

theorem productInWindow (u a b c : ℝ)
    (ha : -10*u ≤ a) (hb : -10*u ≤ b) (hc : -10*u ≤ c)
    (hs : a+b+c ≤ 0) : a ≤ 20*u ∧ b ≤ 20*u ∧ c ≤ 20*u := by
  constructor
  · linarith
  constructor <;> linarith

theorem limitingPower (b e : ℝ) (hh : 3*b-e/2 < 2) :
    b < 2/3 + e/6 := by linarith

theorem balancing (b : ℝ) :
    (∃ e : ℝ, 0 < e ∧ e < b ∧ 3*b+e/2 < 2) ↔ 0 < b ∧ b < 2/3 := by
  constructor
  · rintro ⟨e, he, h, h'⟩
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    use min (b/2) (2-3*b)
    have ha := min_le_left (b/2) (2-3*b)
    have hb := min_le_right (b/2) (2-3*b)
    exact ⟨lt_min (by linarith) (by linarith), by linarith, by linarith⟩

theorem largeLeg (b : ℝ) (hb : b < 4/7) : 3*b+b/2 < 2 := by linarith

theorem sieveError :
    (1:ℚ)/3+1/6+4/500 < 2/3 ∧ (1:ℚ)/500 < 1/3 := by norm_num

end TripleSieve

#print axioms TripleSieve.primeDensity
#print axioms TripleSieve.badDensity
#print axioms TripleSieve.coupledTerms
#print axioms TripleSieve.mainTerm
#print axioms TripleSieve.productInWindow
#print axioms TripleSieve.limitingPower
#print axioms TripleSieve.balancing
#print axioms TripleSieve.largeLeg
#print axioms TripleSieve.sieveError
