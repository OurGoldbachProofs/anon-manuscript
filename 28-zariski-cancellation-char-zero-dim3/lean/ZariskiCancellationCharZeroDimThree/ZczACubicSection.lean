import ZariskiCancellationCharZeroDimThree.ZczAJetLift
import Mathlib.Data.Fin.VecNotation
import ZariskiCancellationCharZeroDimThree.ZczKEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [Field k] [CharZero k]

/-- A global section over the x-line avoids the cusp. -/
noncomputable def aeh_cubicSection (k : Type) [Field k] [CharZero k] :
    Cubic.A k →ₐ[k] Polynomial k := by
  let r : Polynomial k := Polynomial.C ((2 : k)⁻¹)
  have hr : 2 * r = 1 := by
    dsimp only [r]
    rw [← Polynomial.C_ofNat 2, ← map_mul,
      mul_inv_cancel₀ (by simp : (2 : k) ≠ 0), map_one]
  refine Charts.cylPoint ![Polynomial.X, -(r ^ 2), 1 - r * Polynomial.X, -1]
    (h := Cubic.eqn k) ?_ 0
  rw [Cubic.eval_zero]
  change (Polynomial.X : Polynomial k) ^ 2 * -(r ^ 2) + (1 - r * Polynomial.X) ^ 2 +
    (-1) ^ 3 + Polynomial.X = 0
  calc
    _ = (1 - 2 * r) * Polynomial.X := by ring
    _ = _ := by rw [hr, sub_self, zero_mul]

theorem aeh_cubicSection_x : aeh_cubicSection k (Cubic.x k) = Polynomial.X := by
  unfold aeh_cubicSection Cubic.x
  rw [Charts.cylPoint_base]
  rfl

/-- Univariate polynomial substitution with a right inverse is affine linear. -/
theorem aeh_section_linear {B : Type*} [CommRing B] [Algebra k B]
    (g : B →ₐ[k] Polynomial k) (x : B) (hg : g x = Polynomial.X)
    {u : B} {p : Polynomial k} (h : x = Polynomial.aeval u p) :
    ∃ a : k, a ≠ 0 ∧ ∃ b : k, Polynomial.C a * Polynomial.X + Polynomial.C b = p := by
  have hq := congrArg g h
  rw [hg, ← Polynomial.aeval_algHom_apply, ← Polynomial.comp_eq_aeval] at hq
  have hd := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_X, Polynomial.natDegree_comp] at hd
  exact Polynomial.natDegree_eq_one.mp (Nat.eq_one_of_mul_eq_one_right hd.symm)

end ZariskiCancellationCharZeroDimThree
