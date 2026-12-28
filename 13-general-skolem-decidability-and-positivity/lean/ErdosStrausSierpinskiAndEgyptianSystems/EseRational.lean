module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCore
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem exactFraction {k n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Triple k n x y z ↔ (k : ℚ) / n = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  simp only [Triple,hx,hy,hz,true_and]
  field_simp
  constructor
  · intro h
    have g : (k : ℚ)*x*y*z = (n : ℚ)*(x*y+x*z+y*z : ℕ) := by exact_mod_cast h
    push_cast at g
    nlinarith only [g]
  intro h
  have g : (k : ℚ)*x*y*z = (n : ℚ)*((x:ℚ)*y+x*(z:ℚ)+(y:ℚ)*z) := by nlinarith only [h]
  exact_mod_cast g

theorem rationalForm {k n : ℕ} (hn : 0 < n) :
    Sol k n ↔ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (k : ℚ) / n = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨x,y,z,h.1,h.2.1,h.2.2.1,(exactFraction hn h.1 h.2.1 h.2.2.1).mp h⟩
  rintro ⟨x,y,z,hx,hy,hz,h⟩
  exact ⟨x,y,z,(exactFraction hn hx hy hz).mpr h⟩

end Ese
