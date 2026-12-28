import ZariskiCancellationCharZeroDimThree.ZczACubicJet
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- Polynomial interpolation inside a nonzero x-fiber. -/
noncomputable def aeh_segment (a b : L) : Polynomial L :=
  (1 - Polynomial.X) * Polynomial.C a + Polynomial.X * Polynomial.C b

theorem aeh_segment_zero (a b : L) : Polynomial.aeval (0 : L) (aeh_segment a b) = a := by
  simp [aeh_segment]

theorem aeh_segment_one (a b : L) : Polynomial.aeval (1 : L) (aeh_segment a b) = b := by
  simp [aeh_segment]

/-- The coordinates x,y,t,w determine a point when x is nonzero. -/
theorem aeh_cubic_ext (p q : Cubic.A k →ₐ[k] L)
    (hx0 : q (Cubic.x k) ≠ 0) (hx : p (Cubic.x k) = q (Cubic.x k))
    (hy : p (Cubic.y k) = q (Cubic.y k)) (ht : p (Cubic.t k) = q (Cubic.t k))
    (hw : p (Cubic.w k) = q (Cubic.w k)) : p = q := by
  have hz : p (Cubic.z k) = q (Cubic.z k) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx0)
    calc
      _ = p (Cubic.x k ^ 2 * Cubic.z k) := by rw [map_mul, map_pow, hx]
      _ = q (Cubic.x k ^ 2 * Cubic.z k) := by
        simp only [Cubic.relation, map_add, map_pow, hx, hy, ht]
      _ = _ := by rw [map_mul, map_pow]
  refine Charts.extCyl (h := Cubic.eqn k) ?_ hw
  intro i
  fin_cases i
  · exact hx
  · rw [Cubic.z, map_neg, map_neg, neg_inj] at hz
    exact hz
  · exact hy
  · exact ht

theorem aeh_cubic_path (p q : Cubic.A k →ₐ[k] L)
    (hx0 : q (Cubic.x k) ≠ 0) (hx : p (Cubic.x k) = q (Cubic.x k)) :
    ∃ j : Cubic.A k →ₐ[k] Polynomial L,
      j (Cubic.x k) = Polynomial.C (q (Cubic.x k)) ∧
      ((Polynomial.aeval (0 : L)).restrictScalars k).comp j = p ∧
      ((Polynomial.aeval (1 : L)).restrictScalars k).comp j = q := by
  let c := q (Cubic.x k)
  let Y := aeh_segment (p (Cubic.y k)) (q (Cubic.y k))
  let T := aeh_segment (p (Cubic.t k)) (q (Cubic.t k))
  let W := aeh_segment (p (Cubic.w k)) (q (Cubic.w k))
  let Z := Polynomial.C (c ^ 2)⁻¹ * -(Y ^ 2 + T ^ 3 + Polynomial.C c)
  let v : Fin 4 → Polynomial L := ![Polynomial.C c,Z,Y,T]
  have hv : MvPolynomial.aeval v (Cubic.eqn k) = 0 := by
    rw [Cubic.eval_zero]
    change Polynomial.C c ^ 2 * Z + Y ^ 2 + T ^ 3 + Polynomial.C c = 0
    dsimp only [Z]
    rw [← mul_assoc, ← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hx0), map_one]
    ring
  let j := Charts.cylPoint v hv W
  have jx : j (Cubic.x k) = Polynomial.C c := Charts.cylPoint_base v hv W 0
  have jy : j (Cubic.y k) = Y := Charts.cylPoint_base v hv W 2
  have jt : j (Cubic.t k) = T := Charts.cylPoint_base v hv W 3
  have jw : j (Cubic.w k) = W := Charts.cylPoint_X v hv W
  refine ⟨j, jx, ?_, ?_⟩
  · apply aeh_cubic_ext _ _ (hx.trans_ne hx0)
    all_goals simp [jx, jy, jt, jw, Y, T, W, c, aeh_segment, hx]
  · apply aeh_cubic_ext _ _ hx0
    all_goals simp [jx, jy, jt, jw, Y, T, W, c, aeh_segment]

end ZariskiCancellationCharZeroDimThree
