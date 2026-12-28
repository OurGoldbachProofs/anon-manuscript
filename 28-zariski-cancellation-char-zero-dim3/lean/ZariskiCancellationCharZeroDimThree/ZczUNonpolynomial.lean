import ZariskiCancellationCharZeroDimThree.ZczVUnit
import ZariskiCancellationCharZeroDimThree.ZczLAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees



/-- The rational points (0,0,0,0) and (1,-1,0,0) separate the x-coordinate. -/
theorem russell_nonscalar (k : Type) [Field k] :
    X₀ k ∉ (⊥ : Subalgebra k (Cubic.Three k)) := by
  have h0 : MvPolynomial.aeval ![(0 : k),0,0,0] (Cubic.eqn k) = 0 := by
    rw [Cubic.eval_zero]
    change (0 : k) ^ 2 * 0 + 0 ^ 2 + 0 ^ 3 + 0 = 0
    simp
  have h1 : MvPolynomial.aeval ![(1 : k),-1,0,0] (Cubic.eqn k) = 0 := by
    rw [Cubic.eval_zero]
    change (1 : k) ^ 2 * (-1) + 0 ^ 2 + 0 ^ 3 + 1 = 0
    simp
  intro hx
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hx
  have he0 := congrArg (Charts.atPoint _ h0) hr
  have he1 := congrArg (Charts.atPoint _ h1) hr
  rw [AlgHom.commutes, X₀, Charts.atPoint_coord] at he0 he1
  exact zero_ne_one (α := k) (he0.symm.trans he1)

theorem russell_exclusion (k : Type) [Field k] [CharZero k]
    (h : X₀ k ∈ ML k (Cubic.Three k)) :
    ¬ Nonempty (Cubic.Three k ≃ₐ[k] MvPolynomial (Fin 3) k) := by
  apply ML_obstruction (k := k) (Fin 3)
  intro he
  rw [he] at h
  exact russell_nonscalar k h

end ZariskiCancellationCharZeroDimThree.Rees
