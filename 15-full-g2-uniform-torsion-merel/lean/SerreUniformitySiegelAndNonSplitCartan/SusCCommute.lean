import SerreUniformitySiegelAndNonSplitCartan.SusCRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k] {u : k}

/-- Test for membership in the nonsplit torus by commuting with the quadratic generator. -/
def generator (u : k) [h : Fact (¬ IsSquare u)] : (QuadraticAlgebra k u 0)ˣ :=
  Units.mk0 ⟨0,1⟩ (by intro e; exact one_ne_zero (α := k) (congrArg QuadraticAlgebra.im e))

theorem centralizer_test [Fact (¬ IsSquare u)] (g : GL (Fin 2) k)
    (h : g * embed u (generator u) = embed u (generator u) * g) : g ∈ torus u := by
  have e := congrArg Units.val h
  change g.val * !![0,u*1;1,0] = !![0,u*1;1,0] * g.val at e
  have a := congrArg (fun m => m 0 0) e
  have b := congrArg (fun m => m 1 0) e
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b
  let z : QuadraticAlgebra k u 0 := ⟨g.val 0 0,g.val 1 0⟩
  have eq : regular u z = g.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regular,z,a,b]
  have hz : z ≠ 0 := by
    intro ez
    have ge : g.val = 0 := by rw [← eq,ez]; ext i j; fin_cases i <;> fin_cases j <;> simp [regular]
    exact g.ne_zero ge
  exact ⟨Units.mk0 z hz,Units.ext eq⟩

theorem generator_trace [Fact (¬ IsSquare u)] :
    (embed u (generator u)).val.trace = 0 := by
  change (!![(0:k),u*1;1,0]).trace = 0
  simp [Matrix.trace, Fin.sum_univ_two]

end SerreUniformitySiegelAndNonSplitCartan.Cartan
