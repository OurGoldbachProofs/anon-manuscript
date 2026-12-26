import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000

namespace FourthRestriction
open Std Lean.Grind

theorem pole {R : Type} [CommRing R] (p z y h c : R) :
    (p+z-h*(y-c))*(p-z-h*(y+c)) = (p-h*y)^2-(z+h*c)^2 := by grind

theorem resonance {R : Type} [CommRing R] (p h c : R) :
    (p+h*c)^2-(p-h*c)^2=4*p*h*c := by grind

theorem critical {R : Type} [CommRing R] (t x y c r h : R) :
    (y^2-c^2)*x^2-2*h*x*y+t*y+r*x =
     x*((y^2-c^2)*x+(r-2*h*y))+t*y := by grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem growth (t j a l e v u : R) (cost : l > 3*a+5*e ∧ 0 < e)
    (overlap : j ≤ a+e) (length : l-a-e ≤ t) (next : v+t-2*j ≤ u) :
    v+2*e < u := by grind

theorem stop (m v a l e : R) (range : 3*m ≤ 2 ∧ m ≤ v ∧ v ≤ 2*m)
    (loss : 0 ≤ a ∧ 3*a+5*e < l ∧ 0 < e) :
    m-v+a-l < 0 ∧ m-v+(2*v-2)+a-l < 0 := by grind

theorem gain (w x B D G c : R)
    (size : 166 ≤ 1000*x ∧ 1000*x ≤ 167 ∧ 1000*w ≥ 1164)
    (length : w=B+D+G ∧ 0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ G)
    (small : 25*(w-B) ≥ 1)
    (loss : (x ≤ B ∧ 4*x ≤ c) ∨
      (B ≤ x ∧ ((x ≤ B+D ∧ x+3*B ≤ c) ∨ (B+D ≤ x ∧ 4*B+D ≤ c)))) :
    100*(2*c+D+2*G-8*x) ≥ 4 := by grind

theorem lastPair (x q : R) (length : 166 ≤ 1000*x ∧ 1000*x ≤ 167 ∧ 1164 ≤ 1000*q) :
    100*(q-x) > 2 ∧ 100*x > 4 := by grind

theorem heavy (x m : R) (range : 20000*(6*x-1)+1 ≥ 0)
    (cut : 20000*(3-m)+1 ≥ 0) :
    3000*(m-2-2*x) < 1998+3 := by grind

theorem reduce (x m d y : R)
    (cut : 20000*(3-m)+1 ≥ 0) (survive : 20000*(m+d-2*x)+1 ≥ 0)
    (four : 1000*(y+3-4*x) ≤ -15) :
    m+2*d > y := by grind

theorem discard (x m d : R) (survive : 20000*(m+d-2*x)+1 ≥ 0) :
    10000*(m+d-2*x)+1 > 0 := by grind

end FourthRestriction
