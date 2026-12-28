import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.Conj
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Group

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G : Type} [Group G]

def tame (q : ℕ) (x y : G) : Prop := y*x*y⁻¹ = x^q

def defect (q : ℕ) (x y : G) : G := y*x*y⁻¹ * (x^q)⁻¹

theorem defect_one (q : ℕ) (x y : G) : defect q x y = 1 ↔ tame q x y :=
  mul_inv_eq_one

theorem tame_power (n : ℕ) (x y : G) : tame (n+1) x y ↔ ⁅y,x⁆ = x^n := by
  rw [tame,commutatorElement_def,pow_succ,← mul_inv_eq_iff_eq_mul]

theorem tame_wall (p e u : ℕ) (x y : G) :
    tame (u * p^e + 1) x y ↔ ⁅x,y⁆ = (x^(p^e))⁻¹ ^ u := by
  rw [tame_power,mul_comm u,pow_mul,inv_pow,← commutatorElement_inv,inv_eq_iff_eq_inv]

theorem centralizer_case {q : ℕ} {x : G} (h : x^q = x) (y : G) :
    tame q x y ↔ Commute y x := by
  rw [tame,h,mul_inv_eq_iff_eq_mul]
  rfl

end BostonMarkinMinimalRamificationLifting

end
