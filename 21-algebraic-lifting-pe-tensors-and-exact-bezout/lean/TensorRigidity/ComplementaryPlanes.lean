import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.ComplementaryPlanes

open LinearMap Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- A rank bound on both ends of an identity pencil forces an idempotent. -/
theorem idempotent (R : V →ₗ[K] V) (s : ℕ) (dim : finrank K V = 2*s)
    (ha : finrank K (range R) ≤ s) (hb : finrank K (range (LinearMap.id - R)) ≤ s) :
    ∀ x, R (R x) = R x := by
  let S := LinearMap.id - R
  have h : range R ⊔ range S = ⊤ := by
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨R x, mem_range_self _ _, S x, mem_range_self _ _,
      by simp [S]⟩
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (range R) (range S)
  rw [h, finrank_top, dim] at hd
  change finrank K (range S) ≤ s at hb
  have hz : range R ⊓ range S = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  intro x
  have hm : R x - R (R x) ∈ range R ⊓ range S := by
    refine ⟨⟨x - R x, by rw [map_sub]⟩, R x, ?_⟩
    simp [S]
  rw [hz, Submodule.mem_bot] at hm
  exact (sub_eq_zero.mp hm).symm

theorem transfer (R E : V →ₗ[K] V) (a : K) (ha : a ≠ 0)
    (hr : ∀ x, R (E (R x)) = a • R x)
    (hd : finrank K (range E) ≤ finrank K (range R)) :
    ∀ x, E (R (E x)) = a • E x := by
  have inj : Function.Injective (E.domRestrict (range R)) := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    have hxy : E (R x) = E (R y) := h
    have hh := congrArg R hxy
    rw [hr, hr] at hh
    exact Subtype.ext (smul_right_injective _ ha hh)
  have eq : (range R).map E = range E := by
    apply Submodule.eq_of_le_of_finrank_le (by
      rintro _ ⟨x, _, rfl⟩
      exact mem_range_self _ _)
    have hdim := LinearMap.finrank_range_of_inj inj
    rw [LinearMap.range_domRestrict] at hdim
    exact hdim.symm ▸ hd
  intro x
  have hx : E x ∈ (range R).map E := eq.symm ▸ mem_range_self _ _
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
  rw [← hy, hr, map_smul]

theorem five_count (N a : ℕ) (h : N ≤ 1+85+11*a+3*(5-a)) (ha : a ≤ 3) :
    N ≤ 125 := by omega

theorem six_count (N p q : ℕ) (hp : p ≤ 25) (hq : q ≤ 25)
    (h : N ≤ 2 + 2*85+p+q) : N ≤ 222 := by omega

end TensorRigidity.ComplementaryPlanes
