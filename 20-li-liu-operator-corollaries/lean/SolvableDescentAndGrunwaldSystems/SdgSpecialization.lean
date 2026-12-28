import Mathlib.FieldTheory.Finite.Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Separate polynomial nonvanishing from surjectivity of the equations being solved. -/
variable {K I : Type} [Field K] [Fintype K] [Finite I]

def inBudget (p : MvPolynomial I K) : Prop :=
  ∀ i, p.degreeOf i < Fintype.card K

omit [Finite I] in
theorem budget_restrict (p : MvPolynomial I K) (h : inBudget p) :
    p ∈ MvPolynomial.restrictDegree I K (Fintype.card K - 1) := by
  rw [MvPolynomial.mem_restrictDegree]
  exact fun s hs i => MvPolynomial.degreeOf_le_iff.mp (Nat.le_sub_one_of_lt (h i)) s hs

theorem nonzero_point (p : MvPolynomial I K) (h : inBudget p) (hp : p ≠ 0) :
    ∃ x : I → K, MvPolynomial.eval x p ≠ 0 := by
  by_contra! hn
  exact hp (MvPolynomial.eq_zero_of_eval_eq_zero I K p hn (budget_restrict p h))

theorem budget_unique (p q : MvPolynomial I K) (hp : inBudget p) (hq : inBudget q)
    (he : ∀ x, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero I K _ _ (budget_restrict _ ?_)
  · intro x
    rw [map_sub, he x, sub_self]
  · intro i
    exact lt_of_le_of_lt (MvPolynomial.degreeOf_sub_le i p q) (max_lt (hp i) (hq i))

end SolvableDescentAndGrunwaldSystems
