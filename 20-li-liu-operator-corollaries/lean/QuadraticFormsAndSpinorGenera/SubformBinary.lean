import QuadraticFormsAndSpinorGenera.QuadraticPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Binary subforms after a quadratic extension. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

variable {ι F E : Type*} [Fintype ι] [Field F] [Field E] [Algebra F E]
variable {a : ι → F} {d : F}

theorem binary_anis (hn : ¬ IsSquare (-d)) (u v : F) (h : u^2 + d * v^2 = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · exact ⟨by simpa [hv] using h,hv⟩
  exfalso
  refine hn ⟨u/v,?_⟩
  field_simp
  linear_combination -h

theorem binary_subform [NeZero (2 : F)] (ha : Anis a)
    (s : E) (hs : s ^ 2 = algebraMap F E (-d))
    (basis : ∀ z : E, ∃ x y : F, z = algebraMap F E x + algebraMap F E y * s)
    (hn : ¬ IsSquare (-d)) (he : ¬ Anis (algebraMap F E ∘ a)) :
    ∃ (c : F) (T : (F × F) →ₗ[F] (ι → F)), c ≠ 0 ∧ Function.Injective T ∧
      ∀ v, diag a (T v) = c * (v.1^2 + d * v.2^2) := by
  unfold Anis at he
  push Not at he
  obtain ⟨z,hz,hnz⟩ := he
  choose y x heq using fun i => basis (z i)
  obtain ⟨hp,hq⟩ := components s hs hn x y (a := a) (by rw [← funext heq]; exact hz)
  have hx : diag a x ≠ 0 := by
    intro h
    have hx := ha _ h
    have hy := ha y (by rw [hq,h,mul_zero])
    apply hnz
    funext i
    rw [heq,hx,hy]
    simp
  let T : (F × F) →ₗ[F] (ι → F) :=
    { toFun := fun v i => v.1 * x i + v.2 * y i
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  have hT (v : F × F) : diag a (T v) = diag a x * (v.1^2 + d * v.2^2) := by
    change diag a (fun i => v.1 * x i + v.2 * y i) = _
    rw [expand,hp,hq]
    ring
  refine ⟨diag a x,T,hx,?_,hT⟩
  intro u v h
  have hh := hT (u-v)
  rw [map_sub,h,sub_self,show diag a 0 = 0 by simp [diag]] at hh
  obtain ⟨h₁,h₂⟩ := binary_anis hn _ _ ((mul_eq_zero.mp hh.symm).resolve_left hx)
  exact sub_eq_zero.mp (Prod.ext h₁ h₂)

end Cassels
end QuadraticFormsAndSpinorGenera
