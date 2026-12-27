import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdSelfAdjoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G : Type*} [Group G]

theorem rationalSquares (u : MonoidAlgebra ℚ G) :
    traceG (adjG u * u) = ∑ g ∈ u.coeff.support, u.coeff g ^ 2 := by
  simp [traceSquares, pow_two]

theorem rationalPositive {u : MonoidAlgebra ℚ G} (h : u ≠ 0) :
    0 < traceG (adjG u * u) := by
  rw [rationalSquares]
  exact Finset.sum_pos (fun _ hi => sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    (Finsupp.support_nonempty_iff.mpr (mt MonoidAlgebra.coeff_eq_zero.mp h))

theorem rationalReduction :
    NoZeroDivisors (MonoidAlgebra ℚ G) ↔
    ∀ u v : MonoidAlgebra ℚ G, adjG u = u → u * v = 0 → u = 0 ∨ v = 0 := by
  constructor
  · intro h u v _ he
    exact eq_zero_or_eq_zero_of_mul_eq_zero he
  · intro h
    constructor
    intro u v he
    by_cases hu : u = 0
    · exact .inl hu
    have r := h (adjG u * u) v (by rw [adjMul, adjTwice]) (by rw [mul_assoc, he, mul_zero])
    exact .inr (r.resolve_left (fun eq => by
      have p := rationalPositive hu
      rw [eq] at p
      simp [traceG] at p))

end KaplanskyCharZeroAndTorsionFreeGroupRings
