import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! A normalized factor set in additive central coordinates. -/
variable {G A : Type*} [Group G] [AddCommGroup A]

def cocycle (c : G → G → A) : Prop :=
  (∀ x, c 1 x = 0) ∧ (∀ x, c x 1 = 0) ∧
    ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)

def centralMul (c : G → G → A) (x y : A × G) : A × G :=
  (x.1 + y.1 + c x.2 y.2, x.2*y.2)

theorem central_associative (c : G → G → A) (hc : cocycle c) (x y z : A × G) :
    centralMul c (centralMul c x y) z = centralMul c x (centralMul c y z) := by
  apply Prod.ext
  · simp only [centralMul]
    have h := hc.2.2 x.2 y.2 z.2
    calc
      _ = x.1 + y.1 + z.1 + (c x.2 y.2 + c (x.2*y.2) z.2) := by abel
      _ = _ := by rw [h]; abel
  · exact mul_assoc _ _ _

theorem central_identity (c : G → G → A) (hc : cocycle c) (x : A × G) :
    centralMul c (0,1) x = x ∧ centralMul c x (0,1) = x := by
  simp [centralMul,hc.1,hc.2.1]

end SolvableDescentAndGrunwaldSystems
