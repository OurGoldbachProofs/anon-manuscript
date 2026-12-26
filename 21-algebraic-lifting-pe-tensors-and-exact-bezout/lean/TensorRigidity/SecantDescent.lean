import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.SecantDescent

open Module LinearMap

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem complementary (P : V →ₗ[K] V) (hs : ker P ⊔ ker (1 - P) = ⊤) (v : V) :
    P (P v) = P v := by
  have h : v ∈ ker P ⊔ ker (1 - P) := hs.symm ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
  have hpy : P y = y := (sub_eq_zero.mp (show y - P y = 0 from hy)).symm
  simp only [map_add, show P x = 0 from hx, zero_add, hpy]

theorem diagonal_projection (A J : V →ₗ[K] V)
    (h : ker (J.comp A) ⊔ ker (1 - J.comp A) = ⊤)
    (hj : Function.Injective J) (v : V) : A (J (A v)) = A v :=
  hj (complementary _ h v)

/-- Applying an additive square-semilinear map to a relation with fixed
vectors gives a second relation over the same field. -/
theorem square_relation {ι : Type} (s : Finset ι) (f : V →+ V)
    (hs : ∀ (c : K) (x : V), f (c • x) = c^2 • f x) (v : ι → V)
    (hfix : ∀ i, f (v i) = v i) (a : ι → K)
    (hz : ∑ i ∈ s, a i • v i = 0) :
    ∑ i ∈ s, ((a i)^2 - a i) • v i = 0 := by
  simp only [sub_smul, Finset.sum_sub_distrib, hz, sub_zero]
  have he := congrArg f hz
  simpa only [map_sum, hs, hfix, map_zero] using he

theorem fixed_coordinates {ι : Type} (s : Finset ι) (f : V →+ V)
    (hs : ∀ (c : K) (x : V), f (c • x) = c^2 • f x) (v : ι → V)
    (hfix : ∀ i, f (v i) = v i) (a : ι → K)
    (ind : ∀ b : ι → K, ∑ i ∈ s, b i • v i = 0 → ∀ i ∈ s, b i = 0)
    (h : f (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i • v i) :
    ∀ i ∈ s, a i = 0 ∨ a i = 1 := by
  simp only [map_sum, hs, hfix] at h
  have e : ∑ i ∈ s, (a i^2 - a i) • v i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  intro i hi
  have ei : a i^2 - a i = 0 := ind _ e i hi
  have hh : a i * (a i - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, ei]
  exact (mul_eq_zero.mp hh).imp_right sub_eq_zero.mp

theorem dimension_drop [Module.Finite K V] (A B : V →ₗ[K] V) (r : ℕ)
    (ha : finrank K (range A) ≤ r) (hb : finrank K (range B) ≤ r)
    (h : finrank K (range (A+B)) = 2*r) :
    range (A+B) = range A ⊔ range B := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨A x, ⟨x,rfl⟩, B x, ⟨x,rfl⟩, rfl⟩
  · have hd := Submodule.finrank_sup_add_finrank_inf_eq (range A) (range B)
    omega

end TensorRigidity.SecantDescent
