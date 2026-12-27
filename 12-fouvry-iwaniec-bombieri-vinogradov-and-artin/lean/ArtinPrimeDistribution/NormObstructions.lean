import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.NormObstructions

/-- A proper power fails the corresponding prime-divisor test in the unit group. -/
theorem power_test {p : ℕ} [Fact p.Prime] (g z : ZMod p) (hg : g ≠ 0)
    (e k : ℕ) (h : e*k = p-1) (he : 0 < e) (hz : g = z^e) : g^k = 1 := by
  have hn : z ≠ 0 := fun h0 => hg (by rw [hz, h0, zero_pow he.ne'])
  rw [hz, ← pow_mul, h]
  exact ZMod.pow_card_sub_one_eq_one hn

/-- The value of the binary cubic forces a cube in the residue field. -/
theorem cubic {K : Type} [Field K] {x y t : K} (hy : y ≠ 0)
    (h : x^3 + t*y^3 = 0) : t = (-x/y)^3 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 3 hy)]
  linear_combination h

theorem cubic_test {p k : ℕ} [Fact p.Prime] (x y : ZMod p) (hy : y ≠ 0)
    (ht : (2 : ZMod p) ≠ 0) (h : x^3 + 2*y^3 = 0) (hk : 3*k = p-1) :
    (2 : ZMod p)^k = 1 :=
  power_test _ _ ht 3 k hk (by decide) (cubic hy h)

/-- A quartic norm divisible by p forces every negative square to be a square. -/
theorem quartic {K : Type} [Field K] {x y : K} (m : K) (hy : y ≠ 0)
    (h : x^2 + y^4 = 0) : -(m^2) = (m*x/y^2)^2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hy))]
  linear_combination -m^2 * h

theorem quartic_test {p k : ℕ} [Fact p.Prime] (x y m : ZMod p) (hy : y ≠ 0)
    (hm : -(m^2) ≠ 0) (h : x^2 + y^4 = 0) (hk : 2*k = p-1) :
    (-(m^2))^k = 1 :=
  power_test _ _ hm 2 k hk (by decide) (quartic m hy h)

theorem cubic_classes : ∀ x y : ZMod 9, (x^3 + 2*y^3).val % 3 = 2 →
    x^3 + 2*y^3 = 2 ∨ x^3 + 2*y^3 = 8 := by decide

theorem quartic_classes : ∀ x y : ZMod 8, x^2+y^4 = 3 ∨ x^2+y^4 = 5 →
    x^2+y^4 = 5 ∧ x.val % 4 = 2 ∧ y.val % 2 = 1 := by decide

end ArtinPrimeDistribution.NormObstructions
