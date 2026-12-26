import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace AngularNoise
open Std Lean.Grind

theorem powers (t u v : Rat)
    (pos : t > 0 ∧ v > 0 ∧ t+2*v < 2*u)
    (gap : 2*t+4*u < 1) :
    4*t < 1 ∧ 3*t+2*u < 1 ∧ 2*t+2*u < 1 ∧ 3*t < 1 ∧ 4*t-2 < 2*t-1 := by grind

theorem feasible (t : Rat) (h : 0 < t ∧ 4*t < 1) :
    let r := min t (1-4*t)
    let v := r/32
    let u := t/2+2*v
    v > 0 ∧ t+2*v < 2*u ∧ u < t ∧ 2*t+4*u < 1 := by
  dsimp
  grind

theorem leastCost (t u : Rat) (h : t ≤ 2*u ∧ 2*t+4*u < 1) :
    t < 1/4 := by grind

theorem edge (a k m : Nat) (ha : a ≤ k) (h : k^4 ≤ m) :
    a^4 ≤ m ∧ a^3 ≤ a*k^2 := by
  have p := Nat.pow_le_pow_left ha 4
  have q := Nat.mul_le_mul_left a (Nat.pow_le_pow_left ha 2)
  grind

theorem wrap (k n d p a B : Nat)
    (h : 2*d+k ≤ n ∧ n ≤ 2*d+B+a+p ∧ 0 < a ∧ a ≤ k) :
    k-a ≤ B+p ∧ k ≤ a*(1+(k-a)) := by
  have h' := Nat.mul_le_mul_right (k-a) (show 1 ≤ a by omega)
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem samePair (i j k l : Nat)
    (h : i=k ∨ i=l) (s : i+j=k+l) :
    i=k ∧ j=l ∨ i=l ∧ j=k := by omega

theorem cross {R : Type} [CommRing R] (x y : R)
    [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (h : 0 ≤ (x-y)^2) : (x+y)^2 ≤ 2*(x^2+y^2) := by grind

theorem rankTwo {R : Type} [CommRing R] (a b u v l s : R)
    (hu : a*u+b*v=l*u+s*v) (hv : a*v+b*u=l*v+s*u) :
    (a+b)*(u+v)=(l+s)*(u+v) := by grind

theorem linear {R : Type} [CommRing R] (a b t s u v : R) :
    (a*v+b*u)*t+(a*u+b*v)*s=a*(v*t+u*s)+b*(u*t+v*s) := by grind

theorem samples :
    (2:Rat)*(6/25)+4*(6/25)*(17/32) < 1 ∧
    (2:Rat)*(249/1000)+4*(249/1000)*(501/1000) < 1 ∧
    (2:Rat)*(1/4)+4*(1/4)*(1/2)=1 := by decide +kernel

end AngularNoise
