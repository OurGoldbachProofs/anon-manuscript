import SerreUniformitySiegelAndNonSplitCartan.SusCRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k] {u : k}

def mirror (k : Type*) [Field k] : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, -1] (by simp)

theorem mirror_sq : mirror k * mirror k = 1 := by
  apply Units.ext
  change (!![(1:k), 0; 0, -1] * !![1, 0; 0, -1]) = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mirror_inv : (mirror k)⁻¹ = mirror k := inv_eq_of_mul_eq_one_right mirror_sq

theorem mirror_action (z : (QuadraticAlgebra k u 0)ˣ) :
    mirror k * embed u z * (mirror k)⁻¹ =
      embed u (Units.map (QuadraticAlgebra.starAlgEquiv.toMonoidHom) z) := by
  rw [mirror_inv]
  apply Units.ext
  change !![(1:k), 0; 0, -1] * regular u z.val * !![1, 0; 0, -1] =
    regular u (star z.val)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [regular, Matrix.mul_apply, Fin.sum_univ_two]

theorem mirror_normalizes (u : k) :
    mirror k ∈ Subgroup.normalizer ((torus u) : Set (GL (Fin 2) k)) := by
  have dir : ∀ x ∈ torus u, mirror k * x * (mirror k)⁻¹ ∈ torus u := by
    rintro x ⟨z,rfl⟩
    rw [mirror_action]
    exact ⟨_,rfl⟩
  refine Subgroup.mem_normalizer_iff.mpr (fun x => ⟨dir x, fun h => ?_⟩)
  have hh := dir _ h
  rw [← mul_assoc, ← mul_assoc, mirror_sq, one_mul, mul_assoc, mirror_inv, mirror_sq, mul_one] at hh
  exact hh

theorem mirror_outside (u : k) [NeZero (2 : k)] : mirror k ∉ torus u := by
  rintro ⟨z,h⟩
  have h1 : z.val.re = 1 := congrArg (fun g : GL (Fin 2) k => g.val 0 0) h
  have h2 : z.val.re = -1 := congrArg (fun g : GL (Fin 2) k => g.val 1 1) h
  exact NeZero.ne (2 : k) (by linear_combination h2 - h1)

end SerreUniformitySiegelAndNonSplitCartan.Cartan
