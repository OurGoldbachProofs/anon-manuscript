import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.UnitOrbitLattices

/-! Stable subspaces, congruence classes and fibres of the weighted norm. -/

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def stablePart (B : Subalgebra K A) (V : Submodule K A) : Submodule K A where
  carrier := {x | ∀ b ∈ B, x * b ∈ V}
  zero_mem' := fun b _ => by simp
  add_mem' := by
    intro x y hx hy b hb
    rw [add_mul]
    exact V.add_mem (hx b hb) (hy b hb)
  smul_mem' := by
    intro c x hx b hb
    rw [smul_mul_assoc]
    exact V.smul_mem c (hx b hb)

theorem stable_le (B : Subalgebra K A) (V : Submodule K A) : stablePart B V ≤ V := by
  intro x hx
  simpa using hx 1 B.one_mem

theorem stable_mul {B : Subalgebra K A} {V : Submodule K A} {x b : A}
    (hx : x ∈ stablePart B V) (hb : b ∈ B) : x * b ∈ stablePart B V := by
  intro c hc
  rw [mul_assoc]
  exact hx _ (B.mul_mem hb hc)

theorem maximal (B : Subalgebra K A) (V W : Submodule K A)
    (h : W ≤ V) (closed : ∀ x ∈ W, ∀ b ∈ B, x*b ∈ W) :
    W ≤ stablePart B V := by
  intro x hx b hb
  exact h (closed x hx b hb)

theorem antitone (V : Submodule K A) : Antitone fun B : Subalgebra K A => stablePart B V := by
  intro B C h x hx b hb
  exact hx b (h hb)

theorem lattice_residue {M : AddSubgroup A} {a b x : A}
    (member : x*a ∈ M) (difference : x*(b-a) ∈ M) : x*b ∈ M := by
  rw [mul_sub] at difference
  simpa using M.add_mem difference member

variable {G H : Type*} [CommGroup G] [CommGroup H]

theorem norm_fibre (N : G →* H) (x y : G) :
    N y = N x ↔ ∃ k ∈ N.ker, y = x*k := by
  constructor
  · intro h
    refine ⟨x⁻¹*y, ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  · rintro ⟨k,hk,rfl⟩
    rw [MonoidHom.mem_ker] at hk
    rw [map_mul,hk,mul_one]

theorem double_fibre {J : Type*} [CommGroup J] (N : G →* H) (reduction : G →* J)
    (x y : G) :
    N y = N x ∧ reduction y = reduction x ↔
    ∃ k ∈ N.ker ⊓ reduction.ker, y = x*k := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨x⁻¹*y, ⟨?_,?_⟩, by group⟩
    · change N (x⁻¹*y) = 1
      rw [map_mul, map_inv, h₁, inv_mul_cancel]
    · change reduction (x⁻¹*y) = 1
      rw [map_mul, map_inv, h₂, inv_mul_cancel]
  · rintro ⟨k,⟨hk,hr⟩,rfl⟩
    exact ⟨(norm_fibre N x _).2 ⟨k,hk,rfl⟩, (norm_fibre reduction x _).2 ⟨k,hr,rfl⟩⟩

theorem orbit_injective (x : G) {a : G} (ha : Function.Injective fun n : ℕ => a^n) :
    Function.Injective fun n : ℕ => x*a^n := by
  intro i j h
  exact ha (mul_left_cancel h)

end EffectiveSUnitAndSubspace.UnitOrbitLattices

#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.stable_le
#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.stable_mul
#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.maximal
#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.antitone
#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.lattice_residue
#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.norm_fibre
#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.double_fibre
#print axioms EffectiveSUnitAndSubspace.UnitOrbitLattices.orbit_injective
