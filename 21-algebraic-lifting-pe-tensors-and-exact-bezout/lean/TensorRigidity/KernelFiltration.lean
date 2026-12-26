import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.KernelFiltration

open Module LinearMap

variable {K V W X : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- A projected row restriction can miss only the directions killed by
its tail map. -/
theorem invisible (f g : V →ₗ[K] W) (π : W →ₗ[K] X)
    (hr : range (π.comp f) = range (π.comp g))
    (hc : ker π ⊓ (range f ⊔ range g) = ⊥) :
    f.range = g.range := by
  have inj : ∀ x y, π (f x) = π (g y) → f x = g y := by
    intro x y he
    have h : f x - g y ∈ ker π ⊓ (range f ⊔ range g) := by
      refine ⟨?_, Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x,rfl⟩)
        (Submodule.mem_sup_right ⟨y,rfl⟩)⟩
      change π (f x - g y) = 0
      rw [map_sub, he, sub_self]
    rw [hc, Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y, hy⟩ := (show π (f x) ∈ range (π.comp g) from hr ▸ ⟨x, rfl⟩)
    exact ⟨y,(inj x y hy.symm).symm⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x, hx⟩ := (show π (g y) ∈ range (π.comp f) from hr.symm ▸ ⟨y,rfl⟩)
    exact ⟨x,inj x y hx⟩

theorem slice_same (A B C : V →ₗ[K] W) (z w : K)
    (h : A = C + z • B) (g : A = C + w • B) (hd : z ≠ w) :
    B = 0 := by
  have he : (z - w) • B = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (h.symm.trans g)
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd)

theorem full_fibre (a b d : ℕ) (ha : a ≤ d) (hb : b ≤ 1)
    (h : d + 1 ≤ a+b) : a = d ∧ b = 1 := by omega

theorem projection_cost (m i s : ℕ) (hi : i < m) (hs : i < s)
    (k : ℕ) (hk : k + 1 ≤ s) :
    k + (m-i) < m + (s-i) := by omega

theorem ternary_five (N one two three : ℕ)
    (cc : N = one + two + three) (ho : one ≤ 65)
    (hr : (two ≤ 49 ∧ three ≤ 13) ∨ (two ≤ 45 ∧ three ≤ 21)) :
    N ≤ 131 := by omega

end TensorRigidity.KernelFiltration
