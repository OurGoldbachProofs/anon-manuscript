module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k n x y z : ℕ}

theorem Triple.bound (h : Triple k n x y z) (a b c : ℕ)
    (ha : n ≤ a*x) (hb : n ≤ b*y) (hc : n ≤ c*z) : k ≤ a+b+c := by
  obtain ⟨hx,hy,hz,e⟩ := h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x*y*z by positivity)
  nlinarith only [e,Nat.mul_le_mul_right (y*z) ha,Nat.mul_le_mul_right (x*z) hb,
    Nat.mul_le_mul_right (x*y) hc]

theorem Sol.size (h : Sol k n) : k ≤ 3*n := by
  obtain ⟨x,y,z,h⟩ := h
  have aux (u : ℕ) (hu : 0 < u) : n ≤ n*u := Nat.le_mul_of_pos_right n hu
  simpa only [show 3*n = n+n+n by ring] using h.bound n n n (aux x h.1)
    (aux y h.2.1) (aux z h.2.2.1)

theorem noFourOne : ¬Sol 4 1 := fun h => (by decide : ¬4 ≤ 3*1) h.size

theorem noFiveOne : ¬Sol 5 1 := fun h => (by decide : ¬5 ≤ 3*1) h.size

theorem noStrictTwo : ¬Strict 4 2 := by
  rintro ⟨x,y,z,h,a,b⟩
  have hx := h.1
  have h2 : 2*(x*z) ≤ x*y*z := by nlinarith only [Nat.mul_le_mul_right (x*z) (show 2 ≤ y by omega)]
  have h3 : y*z ≤ x*y*z := by nlinarith only [Nat.mul_le_mul_right (y*z) (show 1 ≤ x by omega)]
  have h4 : 3*(x*y) ≤ x*y*z := by nlinarith only [Nat.mul_le_mul_right (x*y) (show 3 ≤ z by omega)]
  nlinarith only [h2,h3,h4,h.2.2.2,show 0 < x*y*z from Nat.mul_pos (Nat.mul_pos hx h.2.1) h.2.2.1]

end Ese
