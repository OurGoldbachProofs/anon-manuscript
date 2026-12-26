import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV5.Sextic

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

theorem independent_lines {X Y : Type} [Zero X] [Zero Y]
    (s t : X → Y) (sep : ∀ x, s x = 0 → t x = 0 → x = 0)
    (x : X) (nz : x ≠ 0) (left : s x = 0) : t x ≠ 0 :=
  fun right => nz (sep x left right)

/-- Two strict kernel vectors with nonzero determinant kill the row of
every common Kummer vector. -/
theorem common_row (x y r s a b : K) (det : x*s - y*r ≠ 0)
    (u : a*x + b*y = 0) (v : a*r + b*s = 0) : a = 0 ∧ b = 0 := by
  have h : a*(x*s - y*r) = (a*x + b*y)*s - (a*r + b*s)*y := by ring
  have k : b*(x*s - y*r) = (a*r + b*s)*x - (a*x + b*y)*r := by ring
  rw [u,v] at h k
  simp only [zero_mul, sub_zero] at h k
  exact ⟨(mul_eq_zero.mp h).resolve_right det,(mul_eq_zero.mp k).resolve_right det⟩

/-- This implication only needs containment of a in the span. It does
not require that the point search fill a local image. -/
theorem span_obstruction {F : Type} [AddCommGroup F] [Module K F]
    (f : E →ₗ[K] F) (R : Set E) (a : E)
    (nz : f a ≠ 0) (sp : a ∈ Submodule.span K R)
    (rows : ∀ r ∈ R, f r = 0) : False := by
  have inc : Submodule.span K R ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (fun r hr => LinearMap.mem_ker.mpr (rows r hr))
  exact nz (LinearMap.mem_ker.mp (inc sp))

theorem strict_choice {I : Type} {F : Type} [AddCommGroup F] [Module K F]
    (bad : I → Prop) (f : E →ₗ[K] F) (R : Set E) (a : E)
    (sp : a ∈ Submodule.span K R) (rows : (∀ i, bad i) → ∀ r ∈ R, f r = 0)
    (idle : f a = 0 → ∃ i, ¬bad i) : ∃ i, ¬bad i := by
  by_cases h : f a = 0
  · exact idle h
  by_contra! all
  exact span_obstruction f R a h sp (rows all)

theorem shallow_layer (t b : Nat) (depth : t + b = 4) (shallow : b = 1) :
    t = 3 := by omega

theorem model_counts :
    8^5 = 32768 ∧ 7*8^4 = 28672 ∧ 224*128 = 28672 ∧
    (196+20+436+20+1332+20+436+20+896+128+128)*28 = 101696 := by
  decide +kernel

end NumberFieldTwoTorsionV5.Sextic
