module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- Positive denominators with the equation cleared of fractions. -/
def Triple (k n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ k*x*y*z = n*(x*y+x*z+y*z)

def Sol (k n : ℕ) : Prop := ∃ x y z, Triple k n x y z

def Strict (k n : ℕ) : Prop := ∃ x y z, Triple k n x y z ∧ x < y ∧ y < z

variable {k n x y z : ℕ}

theorem Strict.sol (h : Strict k n) : Sol k n := by
  obtain ⟨x,y,z,t,_⟩ := h
  exact ⟨x,y,z,t⟩

theorem Triple.flip (h : Triple k n x y z) : Triple k n y x z :=
  ⟨h.2.1,h.1,h.2.2.1,by nlinarith only [h.2.2.2]⟩

theorem Triple.rot (h : Triple k n x y z) : Triple k n y z x :=
  ⟨h.2.1,h.2.2.1,h.1,by nlinarith only [h.2.2.2]⟩

theorem Triple.swap (h : Triple k n x y z) : Triple k n x z y := h.flip.rot

theorem Triple.sort (h : Triple k n x y z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : Strict k n := by
  rcases lt_or_gt_of_ne hxy with e | e
  · rcases lt_or_gt_of_ne hyz with f | f
    · exact ⟨x,y,z,h,e,f⟩
    rcases lt_or_gt_of_ne hxz with g | g
    · exact ⟨x,z,y,h.swap,g,f⟩
    · exact ⟨z,x,y,h.rot.rot,g,e⟩
  rcases lt_or_gt_of_ne hxz with g | g
  · exact ⟨y,x,z,h.flip,e,g⟩
  rcases lt_or_gt_of_ne hyz with f | f
  · exact ⟨y,z,x,h.rot,f,g⟩
  · exact ⟨z,y,x,h.rot.flip,f,e⟩

theorem positiveFactor {a b : ℕ} (h : 0 < a * b) : 0 < b :=
  Nat.pos_of_ne_zero (by intro e; subst b; simp at h)

end Ese
