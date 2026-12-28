import SolvableDescentAndGrunwaldSystems.SdgIndicator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K I J : Type} [Field K] [Fintype K] [Finite I] [Fintype J]

theorem guarded_zero_system (f : J → MvPolynomial I K) (guard : MvPolynomial I K)
    (hb : inBudget (guard * ∏ j, zeroTest (f j))) (u : I → LaurentSeries K)
    (hg : MvPolynomial.aeval u guard ≠ 0)
    (hf : ∀ j, MvPolynomial.aeval u (zeroTest (f j)) ≠ 0) :
    ∃ x : I → K, MvPolynomial.eval x guard ≠ 0 ∧ ∀ j, MvPolynomial.eval x (f j) = 0 := by
  obtain ⟨x,hx⟩ := series_descent _ hb u
    (by rw [map_mul,map_prod]; exact mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)))
  rw [map_mul,map_prod] at hx
  exact ⟨x,left_ne_zero_of_mul hx,fun j => (zeroTest_fiber x _).mp
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) j (Finset.mem_univ _))⟩

omit [Finite I] in
theorem system_budget (f : J → MvPolynomial I K) (guard : MvPolynomial I K)
    (h : ∀ i, guard.degreeOf i + (∑ j, (Fintype.card K - 1) * (f j).degreeOf i)
      < Fintype.card K) : inBudget (guard * ∏ j, zeroTest (f j)) := by
  intro i
  exact lt_of_le_of_lt ((MvPolynomial.degreeOf_mul_le i _ _).trans
    (Nat.add_le_add_left ((MvPolynomial.degreeOf_prod_le i _ _).trans
      (Finset.sum_le_sum fun j _ => test_degree (f j) i)) _)) (h i)

end SolvableDescentAndGrunwaldSystems
