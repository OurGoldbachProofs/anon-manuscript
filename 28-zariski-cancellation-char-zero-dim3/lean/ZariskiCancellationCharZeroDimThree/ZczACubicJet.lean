import ZariskiCancellationCharZeroDimThree.ZczAJetLift
import Mathlib.Data.Fin.VecNotation
import ZariskiCancellationCharZeroDimThree.ZczKEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [Field k]

/-- A point of the singular fiber with nonzero first-order displacement in y. -/
noncomputable def aeh_cubicJet (k : Type) [Field k] : Cubic.A k →ₐ[k] DualNumber k :=
  Charts.cylPoint ![0,0,DualNumber.eps,0] (h := Cubic.eqn k) (by
    rw [Cubic.eval_zero]
    change (0 : DualNumber k) ^ 2 * 0 + DualNumber.eps ^ 2 + 0 ^ 3 + 0 = 0
    rw [DualNumber.eps_pow_two, mul_zero, zero_pow (by decide), add_zero, add_zero, add_zero]) 0

theorem aeh_cubicJet_x : aeh_cubicJet k (Cubic.x k) = 0 :=
  Charts.cylPoint_base _ _ _ _

theorem aeh_cubicJet_y : aeh_cubicJet k (Cubic.y k) = DualNumber.eps :=
  Charts.cylPoint_base _ _ _ _

theorem aeh_cubicJet_t : aeh_cubicJet k (Cubic.t k) = 0 :=
  Charts.cylPoint_base _ _ _ _

/-- No lift of this first jet can stay inside x = 0. -/
theorem aeh_cubic_must_leave (f : Cubic.A k →ₐ[k] Polynomial k)
    (hf : ∀ a, Polynomial.aeval (DualNumber.eps : DualNumber k) (f a) = aeh_cubicJet k a) :
    f (Cubic.x k) ≠ 0 := by
  intro hx
  have he := congrArg f (Cubic.relation k)
  rw [map_mul, map_pow, map_add, map_add, map_pow, map_pow, hx, zero_pow (by decide),
    zero_mul, add_zero] at he
  exact aeh_cusp_jet _ _ ((hf _).trans aeh_cubicJet_y) ((hf _).trans aeh_cubicJet_t) he.symm

/-- No affine presentation of the Koras–Russell cylinder makes x a variable.
This includes all polynomial changes of the ambient coordinates. -/
theorem aeh_cubic_no_coordinate {σ : Type*} (e : Cubic.A k ≃ₐ[k] MvPolynomial σ k)
    (i : σ) : e (Cubic.x k) ≠ MvPolynomial.X i := by
  intro h
  obtain ⟨f, hf, hx⟩ := aeh_lift_coordinates (k := k) (A := Cubic.A k) (σ := σ) e (aeh_cubicJet k)
  exact aeh_cubic_must_leave f hf (hx _ i h aeh_cubicJet_x)

end ZariskiCancellationCharZeroDimThree
