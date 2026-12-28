import Mathlib.Algebra.Group.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Diagonal left translation normalizes the first index without dividing by group order. -/
variable {G A : Type*} [Group G]

def orbitPair (x y z : G) := (x⁻¹*y,x⁻¹*z)

theorem orbit_invariant (g x y z : G) : orbitPair (g*x) (g*y) (g*z) = orbitPair x y z := by
  simp [orbitPair,mul_assoc]

theorem orbit_unique (x y z a b c : G) :
    orbitPair x y z = orbitPair a b c ↔ ∃ g, g*x = a ∧ g*y = b ∧ g*z = c := by
  constructor
  · intro he
    obtain ⟨h,k⟩ := Prod.mk.inj he
    exact ⟨a*x⁻¹,by simp,by rw [mul_assoc,h]; simp,by rw [mul_assoc,k]; simp⟩
  · rintro ⟨g,rfl,rfl,rfl⟩
    exact (orbit_invariant _ _ _ _).symm

theorem normalized_weight (f : G → G → G → A)
    (h : ∀ g x y z, f (g*x) (g*y) (g*z) = f x y z) (x y z : G) :
    f x y z = f 1 (x⁻¹*y) (x⁻¹*z) := by
  simpa using (h x⁻¹ x y z).symm

end SolvableDescentAndGrunwaldSystems
