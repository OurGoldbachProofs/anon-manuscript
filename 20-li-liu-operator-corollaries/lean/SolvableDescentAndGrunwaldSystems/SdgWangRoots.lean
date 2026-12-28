import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! The three square classes cover the odd local cases. -/
variable {K : Type*} [CommRing K]

theorem eighth_root_cases (h : (∃ u : K, u^2 = 2) ∨
    (∃ u : K, u^2 = -2) ∨ (∃ u : K, u^2 = -1)) :
    ∃ y : K, y^8 = 16 := by
  rcases h with ⟨u,h⟩|⟨u,h⟩|⟨u,h⟩
  · exact ⟨u,by rw [show 8 = 2*4 by decide,pow_mul,h]; ring⟩
  · exact ⟨u,by rw [show 8 = 2*4 by decide,pow_mul,h]; ring⟩
  · refine ⟨1+u,?_⟩
    have he : (1+u)^2 = 2*u := by
      calc
        _ = 1 + 2*u + u^2 := by ring
        _ = _ := by rw [h]; ring
    rw [show 8 = 2*4 by decide,pow_mul,he,mul_pow,show 4 = 2*2 by decide,pow_mul u,h]
    ring

theorem higher_power_cases (y : K) (h : y^8 = 16) (k : ℕ) :
    y^(8*2^k) = 16^(2^k) := by rw [pow_mul,h]

end SolvableDescentAndGrunwaldSystems
