import ZariskiCancellationCharZeroDimThree.ZczKNumerator
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k : Type} [Field k]

theorem evaluation (v : Fin 4 → k) (hx : v 0 ≠ 0) :
    ∃ e : A k →ₐ[k] k, ∀ i : Fin 4, e (par k i) = v i := by
  let u : Fin 4 → k := fun i => if i = 0 then v 0
    else if i = 1 then -((v 1)^2+v 0+(v 2)^3)/(v 0)^2 else if i = 2 then v 1 else v 2
  have hu : MvPolynomial.aeval u (eqn k) = 0 := by
    apply (eval_zero k u).mpr
    simp [u]
    field_simp
    ring
  refine ⟨Charts.cylPoint u hu (v 3), ?_⟩
  intro i
  fin_cases i
  · exact Charts.cylPoint_base u hu (v 3) 0
  · exact Charts.cylPoint_base u hu (v 3) 2
  · exact Charts.cylPoint_base u hu (v 3) 3
  · exact Charts.cylPoint_X u hu (v 3)

theorem ev_inj [Infinite k] : Function.Injective (ev k) := by
  intro p q hp
  apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := k) (0 : Fin 4))
  apply MvPolynomial.funext
  intro v
  rw [map_mul, map_mul, MvPolynomial.eval_X]
  by_cases h : v 0 = 0
  · rw [h,zero_mul,zero_mul]
  obtain ⟨e,he⟩ := evaluation v h
  have hg : e.comp (ev k) = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, evX, he, MvPolynomial.aeval_X]
  apply congrArg (v 0 * ·)
  change MvPolynomial.aeval v p = MvPolynomial.aeval v q
  rw [← hg, AlgHom.comp_apply, AlgHom.comp_apply, hp]

end

end ZariskiCancellationCharZeroDimThree.Cubic
