import SharpWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

namespace FiberGain
open Std Lean.Grind

/-- Over a unit square coefficient the incidence equation has at most
    two roots. The opposite case is killed by the nonzero twist. -/
theorem two_roots {A : Type} [CommRing A]
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (B a b : A) (ne : B ≠ 0) (eq : B*a^2=B*b^2) :
    a=b ∨ a= -b := by
  have h := dom B ((a-b)*(a+b)) (by grind)
  have t := dom (a-b) (a+b) (by grind)
  grind

theorem incidence_polynomial {A : Type} [CommRing A] (x y z w a c H : A) :
    ((x^2-a^2)*(y^2-c^2)-2*H*x*y)-((z^2-a^2)*(w^2-c^2)-2*H*z*w) =
    x^2*(y^2-c^2)-z^2*(w^2-c^2)-2*H*(x*y-z*w)+(w^2-y^2)*a^2 := by grind

theorem forbidden_tail (n m s x : Nat) (h : n=m+x) :
    (n-s-m) + min x s = x := by omega

theorem consecutive_cost (x a b : Nat) :
    min x a + min (x-a) b = min x (a+b) := by omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A pivot may lie on any of the four axes, even if all sufficiently
    large primes have been assigned to a single pivot. -/
theorem pivots (x a b c d u v w y : R)
    (nn : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ y)
    (ha : x ≤ u ∨ a ≤ u) (hb : x ≤ v ∨ b ≤ v)
    (hc : x ≤ w ∨ c ≤ w) (hd : x ≤ y ∨ d ≤ y) :
    x ≤ u+v+w+y ∨ a+b+c+d ≤ u+v+w+y := by grind

theorem local_budget (x E u D z m gain : R)
    (inactive : 0 ≤ u) (exceptional : z ≤ D ∧ D+u ≤ E)
    (zeros : 0 ≤ z ∧ z ≤ x)
    (refund : x+3*z ≤ m ∨ D+3*z ≤ m)
    (cost : 2*gain=u+E-u-D+2*m-z) :
    x ≤ gain ∨ E ≤ 2*gain := by grind

theorem all_zero (x E : R) (hx : 0 ≤ x) : x ≤ 4*x-x ∨ E ≤ 2*(4*x-x) := by grind

def Cap (x L t k : R) : Prop :=
  (L ≤ 2*x ∧ k=L-t) ∨
  (2*x ≤ L ∧ L+6*x ≤ 2 ∧ 2*k=L-2*t+2*x) ∨
  (2 ≤ L+6*x ∧ k=1-2*x-t)

theorem geometry (x L t k v a B : R)
    (range : 1 ≤ 7*x ∧ 19*x ≤ 3 ∧ L ≤ 1+x)
    (hk : Cap x L t k)
    (cost : 2*v ≤ 9*x-1+B-L+2*t-2*a)
    (gain : x ≤ a ∨ 1+x-L ≤ 2*a) :
    2*v ≤ 4*x-2*k+B ∧
    (2*v ≤ 7*x-1+B-L+2*t ∨ 2*v ≤ 8*x-2+B+2*t) := by
  unfold Cap at hk
  grind

theorem zero_frequency (x L t k v : R)
    (hk : Cap x L t k)
    (h : v ≤ 2*x-L+t ∨ 2*v ≤ 2*x-L+2*t) (hx : 19*x ≤ 3) :
    v ≤ 2*x-k := by
  unfold Cap at hk
  grind

theorem screening (x b l z r k L t c : R)
    (hx : 19*x+1000000*c ≤ 3) (hc : 0 < c)
    (hx0 : 1 ≤ 7*x) (hl : 0 ≤ l) (hz : 0 ≤ z) (hb : z ≤ 2*b) (hr : z ≤ r)
    (hL : r+2*t ≤ L ∧ L ≤ 1+x) (ht : 0 ≤ t)
    (hk : Cap x L t k) (keep : 2*b+l+k ≤ 2*x+z+2*c) :
    r ≤ 2*k ∧ b+l ≤ 2*x+2*c ∧ 19*b < 4 ∧
    1+x+4*b-z+2*l < 2 ∧ 2*(1+x)+2*b < 4 ∧ 2*x+l-1 ≤ -2*c := by
  unfold Cap at hk
  grind

theorem short_screen (x b z k c : R) (hx : 0 ≤ x ∧ 7*x ≤ 1)
    (small : 0 < c ∧ 1000000*c ≤ 1)
    (dep : z ≤ 2*b) (gain : z ≤ k ∨ z+2*x ≤ 2*k)
    (keep : 2*b+k ≤ 2*x+z+2*c) : 19*b < 4 := by grind

theorem remainder_range (x L t k v : R) (hx : 1 ≤ 7*x ∧ 19*x ≤ 3)
    (h : v ≤ L ∧ v ≤ 3*(L-2*t)) (ht : 0 ≤ t ∧ L ≤ 1+x)
    (early : 5*L ≤ 4 ∨ 15*(L-2*t) ≤ 4)
    (cap : Cap x L t k) (small : k ≤ 2*x) :
    1+x+v < 2 ∧ L-2*t ≤ 4*x := by
  unfold Cap at cap
  grind

theorem higher (j r h : Nat) (hj : 19*j < 4*h)
    (hr : 19*r ≤ 49*h) : h+r+2*j < 4*h := by omega

theorem windows :
    (3:Rat)/19-8/51=1/969 ∧ 44/19-(118:Rat)/51=2/969 ∧
    (3:Rat)/16 < 61/200 ∧ (61:Rat)/200 < 121/204 ∧
    (121:Rat)/204 < 49/76 ∧ (4:Rat)-8/19-49/19=1 := by decide +kernel

end FiberGain
