module
public import QuarticDelPezzoAndKummerBrauerManin.QdpLocalTests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

def Y13 {R : Type} [CommRing R] (a b u v x y z : R) : Prop :=
  y^2 - 13*x^2 = u*v ∧ z^2 - 13*x^2 = (a*u - 13*v)*(u-b*v)

theorem positiveY : Y13 (1:ℤ) 12 1 0 0 0 1 := by unfold Y13; decide

theorem positiveY' : Y13 (12:ℤ) 1 1 (-3) 2 7 16 := by unfold Y13; decide

theorem residue_step (a b u v x : ZMod 13) (h : a*b = -1) (hb : b ≠ 0)
    (e : u*v = -x^2) (k : (a*u-v)*(-b*v) = -x^2) : v = 0 ∧ x = 0 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have m : b*v^2 = 0 := by
    linear_combination k - e + u*v*h
  have hv := (sq_eq_zero_iff.mp ((mul_eq_zero.mp m).resolve_left hb))
  rw [hv, mul_zero] at e
  exact ⟨hv,sq_eq_zero_iff.mp (neg_eq_zero.mp e.symm)⟩

theorem nonsquare_ratio (u v : ZMod 13) (h : u ≠ 0) :
    ∀ y : ZMod 13, y^2 ≠ u*(2*u-13*v) := by
  intro y e
  apply mod_thirteen_unit u h y
  have z : (13 : ZMod 13) = 0 := by decide
  rw [e,z];ring

end Qdp
