import ZariskiCancellationCharZeroDimThree.ZczGFiber
import ZariskiCancellationCharZeroDimThree.ZczGCoordinate
import ZariskiCancellationCharZeroDimThree.ZczGNontrivialLine
import ZariskiCancellationCharZeroDimThree.ZczGRigidPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [Field k]

/-- Over characteristic zero no polynomial cylinder chart can preserve x, for
any positive exponent. This excludes every x-preserving compression of the
displayed characteristic-two construction. -/
theorem gupta_must_move_x [CharZero k] {σ : Type*} {m : ℕ} (hm : 0 < m)
    (e : Charts.Cyl (guptaEquation k m) ≃ₐ[k] MvPolynomial σ k) (i : σ) :
    e (Charts.base (guptaEquation k m) 0) ≠ MvPolynomial.X i := by
  let p : Fin 4 → k := ![0,0,0,0]
  let q : Fin 4 → k := ![0,0,0,-1]
  have hp : MvPolynomial.aeval p (guptaEquation k m) = 0 := by
    rw [gupta_zero_iff]
    change (0 : k) ^ m * 0 = 0 ^ 4 + 0 + 0 ^ 6
    simp
  have hq : MvPolynomial.aeval q (guptaEquation k m) = 0 := by
    rw [gupta_zero_iff]
    change (0 : k) ^ m * 0 = 0 ^ 4 + (-1) + (-1) ^ 6
    ring
  let v := Charts.base (guptaEquation k m)
  have he := (gupta_zero_iff (k := k) (R := Charts.Cyl (guptaEquation k m)) m v).mp
    (Charts.base_zero (guptaEquation k m))
  refine gupta_fiber_obstruction e (Charts.cylPoint p hp 0) (Charts.cylPoint q hq 0)
    (x := v 0) (y := v 1) (z := v 2) (t := v 3) (n := 2) (m := 4) hm he ?_ ?_ ?_ i
  · simp [v, p]
  · simp [v, q]
  · dsimp only [v]
    rw [Charts.cylPoint_base, Charts.cylPoint_base]
    exact (show (0 : k) ≠ -1 by simp)

/-- The obstruction is stable under arbitrary changes of the ambient coordinates. -/
theorem gupta_no_rectification [CharZero k] {σ : Type*} {m : ℕ} (hm : 0 < m)
    (e : Charts.Cyl (guptaEquation k m) ≃ₐ[k] MvPolynomial σ k)
    (F : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (i : σ) :
    F (e (Charts.base (guptaEquation k m) 0)) ≠ MvPolynomial.X i :=
  gupta_must_move_x hm (e.trans F) i

/-- In characteristic two both the line and the x-preserving
cylinder equivalence exist. -/
theorem gupta_two_witness [CharP k 2] (m : ℕ) :
    Nonempty (Charts.Hyp (guptaPlane k) ≃ₐ[k] Polynomial k) ∧
      (∃ e : Charts.Cyl (guptaEquation k m) ≃ₐ[k] MvPolynomial (Fin 4) k,
        e (Charts.base (guptaEquation k m) 0) = MvPolynomial.X 0) :=
  ⟨(gupta_nontrivial_line k).1, guptaCylinder k m, gupta_preserves_x k m⟩

end ZariskiCancellationCharZeroDimThree
