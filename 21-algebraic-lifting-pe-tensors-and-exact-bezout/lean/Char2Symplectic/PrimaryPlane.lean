import Char2Symplectic.Observation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Polynomial Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On a double primary component the mixed second coefficient
gives this anticommutator. A scalar Jordan block is excluded. -/
theorem jordanNonzero (N A : End K V) (v : V) (nv : v ≠ 0)
    (eq : N (A v) + A (N v) = v) : N ≠ 0 := by
  rintro rfl
  simp [nv.symm] at eq

theorem upperCompression (N A : End K V) (v : V) (e : N v = 0)
    (eq : N (A v) + A (N v) = 0) : N (A v) = 0 := by
  simpa [e] using eq

/-- After clearing the two resolvent denominators on an invariant
plane, evaluate at minus the second diagonal entry. -/
theorem planeSplit (a b c d u v : K)
    (eq : (X+C d)^2 = (C u*(X+C d)+C v*C c) *
      ((X+C a)*(X+C d)-C b*C c)) : b*c = 0 := by
  by_contra ne
  have e := congrArg (fun p : K[X] => p.eval (-d)) eq
  simp [ne] at e
  have z : v*c = 0 := by
    exact mul_eq_zero.mpr e
  have h : C v*C c = (0 : K[X]) := by rw [← map_mul,z,map_zero]
  rw [h,add_zero,pow_two,mul_comm (C u),mul_assoc] at eq
  have nz : X+C d ≠ 0 := X_add_C_ne_zero d
  have f := mul_left_cancel₀ nz eq
  have t := congrArg (fun p : K[X] => p.eval (-d)) f
  have un : u ≠ 0 := by
    intro hu
    rw [hu,map_zero,zero_mul] at f
    exact nz f
  simp [ne,un] at t

/-- An operator commuting with every polynomial in B on a cyclic
vector acts by a polynomial on the resulting orbit. -/
theorem extendCommutation (A B : End K V) (v : V) (h : ∀ m : ℕ,
    A ((B^m) v) = (B^m) (A v)) (n : ℕ) :
    A (B ((B^n) v)) = B (A ((B^n) v)) := by
  have e := h (n+1)
  rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp] at e
  exact (by rw [h n]; exact e)

/-- When a degree-two factor kills the vector, differentiation on a
direction killing that vector leaves just the one-step companion. -/
theorem quadraticDirection (P A Q : End K V) (v : V) (a : K) (hv : P v = 0) :
    Q ((A - a • (1 : End K V)) (P v) + P ((A - a • (1 : End K V)) v)) =
      Q (P (A v)) := by simp [hv]

/-- A subspace outside the first orbit is at most a line if its
projection to a plane with a common nonzero vector is injective. -/
theorem residualLine [FiniteDimensional K V] (S P Q : Submodule K V)
    (sp : S ≤ P) (dim : finrank K P = 2) (dis : Disjoint S Q)
    (v : V) (nv : v ≠ 0) (vp : v ∈ P) (vq : v ∈ Q) :
    finrank K S ≤ 1 := by
  have lt : S < P := lt_of_le_of_ne sp (by
    intro h
    exact nv (Submodule.disjoint_def.mp dis v (h.symm ▸ vp) vq))
  have h := Submodule.finrank_lt_finrank_of_lt lt
  omega

theorem residualInvariant (A : End K V) (U S : Submodule K V)
    (u : ∀ x ∈ U, A x ∈ U) (s : ∀ x ∈ S, A x ∈ S) :
    ∀ x ∈ U ⊔ S, A x ∈ U ⊔ S := by
  intro x hx
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,u _ hp,_,s _ hq,rfl⟩

end Char2Symplectic.Spectrum
