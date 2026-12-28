import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import LabuteMildnessAndTameGaloisSystems.LmtCutSystem
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

variable [Fintype A]

theorem circuit_kill (s : Equiv.Perm A) (u v x : A → F)
    (h : ∀ i, u i * x i = v i * x (s i))
    (hn : (∏ i, u i) ≠ ∏ i, v i) : ∃ i, x i = 0 := by
  classical
  by_contra he
  have hx : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ k => he ⟨i,k⟩
  apply hn
  apply mul_right_cancel₀ hx
  calc
    _ = ∏ i, u i * x i := (Finset.prod_mul_distrib).symm
    _ = ∏ i, v i * x (s i) := Finset.prod_congr rfl fun i _ => h i
    _ = _ := by rw [Finset.prod_mul_distrib,Equiv.prod_comp s x]

end LabuteMildnessAndTameGaloisSystems

end
