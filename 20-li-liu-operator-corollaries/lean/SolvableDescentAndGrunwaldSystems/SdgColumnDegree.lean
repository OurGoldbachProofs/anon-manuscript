import SolvableDescentAndGrunwaldSystems.SdgSpecialization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Each Leibniz term uses exactly one entry from each column. -/
variable {K I J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem determinant_degree (M : Matrix J J (MvPolynomial I K)) (i : I)
    (d : J → ℕ) (hd : ∀ a b, (M a b).degreeOf i ≤ d b) :
    M.det.degreeOf i ≤ ∑ b, d b := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le ?_)
  intro σ _
  refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial I K),
    MvPolynomial.degreeOf_C, zero_add]
  exact (MvPolynomial.degreeOf_prod_le i _ _).trans
    (Finset.sum_le_sum fun b _ => hd (σ b) b)

def columnBudget [Fintype K] (M : Matrix J J (MvPolynomial I K)) (d : I → J → ℕ) : Prop :=
  (∀ i a b, (M a b).degreeOf i ≤ d i b) ∧ ∀ i, ∑ b, d i b < Fintype.card K

theorem determinant_budget [Fintype K] (M : Matrix J J (MvPolynomial I K)) (d : I → J → ℕ)
    (h : columnBudget M d) : inBudget M.det :=
  fun i => lt_of_le_of_lt (determinant_degree M i _ (h.1 i)) (h.2 i)

end SolvableDescentAndGrunwaldSystems
