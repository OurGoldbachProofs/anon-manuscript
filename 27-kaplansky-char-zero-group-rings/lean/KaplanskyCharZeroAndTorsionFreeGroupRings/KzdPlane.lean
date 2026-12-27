import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdHalfEdges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {D X Y G : Type*} [Fintype D] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Group G]

theorem sameStep (g h t : G) : (g*t)*(h*t)⁻¹ = g*h⁻¹ := by
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

omit [Group G] in
theorem binaryDegree (q : ℕ) (h : q = 1 ∨ q = 3 ∨ q = 129 ∨ q = 131) (g : G) :
    q • (MonoidAlgebra.single g (1 : ZMod 2)) = MonoidAlgebra.single g 1 := by
  have hd : (q : ZMod 2) = 1 := by rcases h with rfl|rfl|rfl|rfl <;> decide
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod 2), hd, one_smul]

theorem planeZero (g : X → G) (h : Y → G) (tail : D → X × Y) (flip : D → D)
    (rev : Function.Involutive flip) (free : ∀ d, flip d ≠ d)
    (step : ∀ d, ∃ t : G, g (tail (flip d)).1 = g (tail d).1 * t ∧
      h (tail (flip d)).2 = h (tail d).2 * t)
    (deg : ∀ v, let q := (Finset.univ.filter (fun d => tail d = v)).card
                q = 1 ∨ q = 3 ∨ q = 129 ∨ q = 131) :
    (∑ i, MonoidAlgebra.single (g i) (1 : ZMod 2)) *
    (∑ j, MonoidAlgebra.single (h j)⁻¹ (1 : ZMod 2)) = 0 := by
  let w := fun v : X × Y => MonoidAlgebra.single (g v.1 * (h v.2)⁻¹) (1 : ZMod 2)
  have hop (d : D) : w (tail d) + w (tail (flip d)) = 0 := by
    obtain ⟨t,ht,hs⟩ := step d
    unfold w
    rw [ht, hs, sameStep, ← MonoidAlgebra.single_add, show (1:ZMod 2)+1=0 by decide,
      MonoidAlgebra.single_zero]
  have he := oddCancellation tail flip w rev free hop (fun v => binaryDegree _ (deg v) _)
  rw [Finset.sum_mul]
  simpa only [w, Fintype.sum_prod_type, Finset.mul_sum,
    MonoidAlgebra.single_mul_single, one_mul] using he

omit [DecidableEq X] in
theorem rootSurvives (g : X → G) (r : X) (hg : g r = 1) (h : ∀ x, g x = 1 → x = r) :
    (∑ x, MonoidAlgebra.single (g x) (1 : ZMod 2)) ≠ 0 := by
  classical
  intro eq
  have he := congrArg (fun u => u.coeff (1 : G)) eq
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at he
  rw [Finset.sum_eq_single r] at he
  · simp [hg] at he
  · intro i _ ne; simp; exact fun e => ne (h i e)
  · simp

end KaplanskyCharZeroAndTorsionFreeGroupRings
