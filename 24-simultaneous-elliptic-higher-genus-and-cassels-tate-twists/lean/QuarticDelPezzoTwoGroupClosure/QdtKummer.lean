module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {S T D : Type} [AddCommGroup S] [AddCommGroup T] [AddCommGroup D]
    [Module (ZMod 2) S] [Module (ZMod 2) T] [Module (ZMod 2) D]
    [FiniteDimensional (ZMod 2) S] [FiniteDimensional (ZMod 2) D]

omit [FiniteDimensional (ZMod 2) D] in
theorem exact_accounting (p : S →ₗ[ZMod 2] D) (sur : Function.Surjective p)
    (t r : ℕ) (mw : Module.finrank (ZMod 2) p.ker = t+r) :
    Module.finrank (ZMod 2) S = t+r+Module.finrank (ZMod 2) D := by
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, mw] at h
  omega

theorem collapse (p : S →ₗ[ZMod 2] D) (sur : Function.Surjective p)
    (t r : ℕ) (mw : Module.finrank (ZMod 2) p.ker = t+r)
    (ev : Even (Module.finrank (ZMod 2) D))
    (small : Module.finrank (ZMod 2) S ≤ t+1) :
    Module.finrank (ZMod 2) D = 0 ∧ r ≤ 1 ∧ ∀ a, a ∈ p.ker := by
  have := exact_accounting p sur t r mw
  rw [Nat.even_iff] at ev
  have hz : Module.finrank (ZMod 2) D = 0 := by omega
  have := Module.finrank_zero_iff.mp hz
  exact ⟨hz,by omega,fun a => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)⟩

theorem rank_one [FiniteDimensional (ZMod 2) T] (p : S →ₗ[ZMod 2] D)
    (sur : Function.Surjective p) (i : T →ₗ[ZMod 2] S) (hi : Function.Injective i)
    (r : ℕ) (mw : Module.finrank (ZMod 2) p.ker = Module.finrank (ZMod 2) T + r)
    (ev : Even (Module.finrank (ZMod 2) D))
    (small : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) T + 1)
    (a : S) (ha : a ∉ i.range) : r = 1 ∧ a ∈ p.ker := by
  obtain ⟨hz,_,h⟩ := collapse p sur _ r mw ev small
  have lt := Submodule.finrank_lt_finrank_of_lt
    (show i.range < (⊤ : Submodule (ZMod 2) S) from
      ⟨le_top,fun bad => ha (bad (Submodule.mem_top))⟩)
  rw [finrank_top,LinearMap.finrank_range_of_inj hi] at lt
  have := exact_accounting p sur _ r mw
  exact ⟨by omega,h a⟩

/-- Four-torsion can kill the map from rational two-torsion to the quotient. -/
theorem cyclic_four :
    (∀ z : ZMod 4, z+z = 0 → ∃ u : ZMod 4, u+u = z) ∧
    (¬ ∃ u : ZMod 4, u+u = 1) := by decide

omit [FiniteDimensional (ZMod 2) D] in
theorem radial_collapse (B : LinearMap.BilinForm (ZMod 2) S)
    (p : S →ₗ[ZMod 2] D) (ev : Even (Module.finrank (ZMod 2) (B.ker.map p)))
    (bound : Module.finrank (ZMod 2) (B.ker.map p) ≤ 1)
    (a : S) (ha : a ∈ B.ker) : p a = 0 := by
  rw [Nat.even_iff] at ev
  have h := Submodule.finrank_eq_zero.mp
    (show Module.finrank (ZMod 2) (B.ker.map p) = 0 by omega)
  have e : p a ∈ B.ker.map p := ⟨a,ha,rfl⟩
  rw [h] at e
  exact e

end Qdt
