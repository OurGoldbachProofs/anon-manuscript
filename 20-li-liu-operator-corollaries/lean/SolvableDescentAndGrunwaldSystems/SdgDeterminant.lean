import SolvableDescentAndGrunwaldSystems.SdgColumnDegree
import SolvableDescentAndGrunwaldSystems.SdgLaurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K I J : Type} [Field K] [Fintype K] [Finite I] [Fintype J] [DecidableEq J]

theorem matrix_descent (M : Matrix J J (MvPolynomial I K)) (d : I → J → ℕ)
    (h : columnBudget M d) (u : I → LaurentSeries K)
    (hu : ((MvPolynomial.aeval u).toRingHom.mapMatrix M).det ≠ 0) :
    ∃ x : I → K, ((MvPolynomial.eval x).mapMatrix M).det ≠ 0 := by
  rw [← RingHom.map_det] at hu
  obtain ⟨x,hx⟩ := series_descent M.det (determinant_budget M d h) u hu
  exact ⟨x,by rwa [← RingHom.map_det]⟩

theorem weighted_descent (p : MvPolynomial I K) (M : Matrix J J (MvPolynomial I K))
    (d : I → J → ℕ) (hd : ∀ i a b, (M a b).degreeOf i ≤ d i b)
    (h : ∀ i, p.degreeOf i + (∑ b, d i b) < Fintype.card K)
    (u : I → LaurentSeries K) (hp : MvPolynomial.aeval u p ≠ 0)
    (hm : MvPolynomial.aeval u M.det ≠ 0) :
    ∃ x : I → K, MvPolynomial.eval x p ≠ 0 ∧ ((MvPolynomial.eval x).mapMatrix M).det ≠ 0 := by
  have hb : inBudget (p * M.det) := fun i =>
    lt_of_le_of_lt ((MvPolynomial.degreeOf_mul_le i _ _).trans
      (Nat.add_le_add_left (determinant_degree M i _ (hd i)) _)) (h i)
  obtain ⟨x,hx⟩ := series_descent (p * M.det) hb u (by rw [map_mul]; exact mul_ne_zero hp hm)
  rw [map_mul, RingHom.map_det] at hx
  exact ⟨x,left_ne_zero_of_mul hx,right_ne_zero_of_mul hx⟩

end SolvableDescentAndGrunwaldSystems
