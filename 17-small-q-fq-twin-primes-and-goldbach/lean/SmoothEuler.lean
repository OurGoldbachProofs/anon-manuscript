import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace SmoothEuler
open Std Lean.Grind

theorem distance (K a k d N P : Nat)
    (length : 2*d+K ≤ N) (reach : N ≤ k+a+P) :
    K-a ≤ (k-2*d)+P := by omega

theorem wrap (u r k V d N : Nat) (high : 2*d ≤ N ∧ 4*V < d ∧ k ≤ 3*d)
    (travel : (r-u)*N ≤ k+V) : r ≤ u+1 := by
  by_cases h : r ≤ u+1
  · exact h
  have lo : 2 ≤ r-u := by omega
  have aux := Nat.mul_le_mul_right N lo
  omega

theorem centered (m r a : Nat) (inside : r < m ∧ m ≤ r+a) : m-r ≤ a := by omega

theorem collisionCount (n m u : Nat) (small : n ≤ m) :
    n*(m-u) ≤ m*m := Nat.mul_le_mul small (Nat.sub_le _ _)

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem powers (x z : R)
    (choice : 0<x ∧ x<2*z ∧ 4*x+4*z<1) :
    6*x<1 ∧ 2*(2*x+z)<1 ∧ 2*(x+z)<1 ∧ 3*x<1 ∧ 2*x<1 := by grind

theorem choice (x : R) (admissible : 0<x ∧ 6*x<1) :
    4*x < 1-2*x ∧ 8*x+(1-2*x)<2 := by grind

theorem envelope (A B D Y : R) (dist : D ≤ A+B) (upper : Y ≤ 1+D) :
    Y ≤ 1+A+B := by grind

theorem gram (x y z : R) (pos : 0 ≤ x+y-2*z) (h : x ≤ y) : z ≤ y := by grind

theorem sample : 4*(1/10:Rat)+4*(3/50)<1 ∧ 4*(4/25:Rat)+4*(17/200)<1 ∧
    2*(17:Rat)/35<1 ∧ (3/2:Rat)^2<3 ∧ (3/2:Rat)<(3/2:Rat)^2 := by decide +kernel

end SmoothEuler
