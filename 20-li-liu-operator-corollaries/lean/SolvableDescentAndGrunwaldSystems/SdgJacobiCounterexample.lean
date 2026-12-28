import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Exact coefficient computations for the local factor of Proposition 5.4.
Pairs of integers stand for Gaussian integers in the basis 1, i. -/
def gaussianProduct (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)

def jacobiArguments (a b : ℤ × ℤ) : ℚ × ℚ :=
  let c := gaussianProduct a b
  (((a.1:ℚ)^2 + (a.2:ℚ)^2) * b.2 / c.2, (c.2:ℚ) / a.2)

theorem jacobi_squares :
    ∃ a b : ℤ × ℤ, a = gaussianProduct (2,1) (2,1) ∧
      b = gaussianProduct (1,4) (1,4) ∧
      a = (3,4) ∧ b = (-15,8) ∧ gaussianProduct a b = (-77,-36) ∧
      jacobiArguments a b = (-2*(5/3 : ℚ)^2,-1*(3:ℚ)^2) := by
  refine ⟨(3,4),(-15,8),?_⟩
  norm_num [jacobiArguments, gaussianProduct]

theorem jacobi_coprime : Nat.gcd 77 36 = 1 ∧ (77^2 + 36^2 : ℕ) = 85^2 := by decide

theorem jacobi_real_norm {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y : F) : x^2 + 2*y^2 ≠ -1 := by
  nlinarith [sq_nonneg x,sq_nonneg y]

/- A primitive integral 2-adic solution would have an odd coordinate. -/
set_option maxHeartbeats 1200000 in
theorem jacobi_dyadic_norm :
    ∀ x y z : Fin 8, (x.val^2 + 2*y.val^2 + z.val^2) % 8 = 0 →
      x.val % 2 = 0 ∧ y.val % 2 = 0 ∧ z.val % 2 = 0 := by decide

end SolvableDescentAndGrunwaldSystems
