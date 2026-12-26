import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

namespace FoldBounds
open Std Lean.Grind

theorem one (d K k N a : Int)
    (h : 2*d+K ≤ N ∧ 0 ≤ k-N+a) :
    K-a ≤ max 0 (k-2*d) := by omega

theorem two (d K k N m a b L : Int)
    (h : 2*d+K ≤ N ∧ m=d-1 ∧ k ≤ 2*d+L ∧ L ≤ d ∧ a ≤ K ∧ b ≤ K) :
    k-2*N+a+b < 1-m := by omega

theorem three (d K k N m L : Int)
    (h : 2*d+K ≤ N ∧ m=d-1 ∧ k ≤ 2*d+L ∧ 5*L ≤ d ∧ 0 ≤ K ∧ 0 < d) :
    k < 3*(N-L)-3*m+6 := by omega

theorem turns (m N v r k u : Nat)
    (h : 2*m ≤ N ∧ m>0 ∧ r*N ≤ u*m+k+v) :
    2*r*m ≤ u*m+k+v := by
  have : r*(2*m) ≤ r*N := Nat.mul_le_mul_left r h.1
  grind

theorem pairing (c a i f : Nat)
    (h : f+a=i+c) : a-min i a ≤ c := by omega

theorem direction (k m a : Int) :
    k+a-m = k-m+a := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem room (t b : R)
    (h : 0<t ∧ t<2*b ∧ t+4*b<1) :
    2*(t+b)<1 ∧ 3*t<1 ∧ 3*b<1 ∧ 5*t<2 ∧
    8*t<3 ∧ 2*b+t < 1 ∧ 4*b+t-2 < -1 := by grind

theorem binary (t b n : R)
    (h : 2*n=2*(t+b)-1 ∧ t+4*b<1) :
    4*n-3*t < -1 := by grind

theorem ternary (t b n : R)
    (h : 2*n=2*(t+b)-1 ∧ 0<t ∧ t<2*b ∧ t+4*b<1) :
    6*n-3*t < -1 := by grind

theorem choose (t b : R) (h : 0<t ∧ 3*t<1 ∧ 8*b=1+t) :
    t < 2*b ∧ t+4*b<1 := by grind

theorem width (M L K d : Nat)
    (h : M ≥ K ∧ L>M^2 ∧ M*L ≤ d ∧ 0<M) :
    K^3 < d := by
  have h1 := Nat.mul_le_mul h.1 h.1
  have h2 := Nat.mul_lt_mul_of_pos_left h.2.1 h.2.2.2
  have h3 := Nat.mul_le_mul h.1 h1
  grind

end FoldBounds
