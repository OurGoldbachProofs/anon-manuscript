import AffineShiftedStrip.CartierDeletion.TopDigits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7000000

namespace AffineShiftedStrip.CartierDeletion
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Difference divided by the first power of the uniformizer that occurs.
    No inverse of that power occurs in the formula. -/
def normalized (x y a c d e z H : R) : R :=
  2*H*(d*y+e*x+z*d*e) - (2*x*d+z*d^2)*(y^2-c^2)
    - (2*y*e+z*e^2)*((x+z*d)^2-a^2)

theorem normalized_phase (x y a c d e z H : R) :
    phase x y a c H - phase (x+z*d) (y+z*e) a c H =
    z * normalized x y a c d e z H := by
  unfold normalized phase
  grind

/-- Homogeneous linear part in d,e when z vanishes. -/
theorem tangent_phase (x y a c d e H : R) :
    normalized x y a c d e 0 H =
    2*d*(H*y-x*(y^2-c^2)) + 2*e*(H*x-y*(x^2-a^2)) := by
  unfold normalized
  grind

theorem sheet (a e : R) :
    normalized 1 1 a 0 1 e 0 2 = 2*(1+(1+a^2)*e) := by
  unfold normalized
  grind

/-- Third and fourth terms left after subtracting the linear and
    quadratic parts of a single copy. -/
theorem cubic_part (x y a c H u v w t : R) :
    phase (x+u) (y+v) (a+w) (c+t) H - phase x y a c H =
    2*(x*u-a*w)*(y^2-c^2) + 2*(y*v-c*t)*(x^2-a^2) - 2*H*(x*v+y*u)
    + (u^2-w^2)*(y^2-c^2) + (v^2-t^2)*(x^2-a^2)
    + 4*(x*u-a*w)*(y*v-c*t) - 2*H*u*v
    + 2*((x*u-a*w)*(v^2-t^2)+(y*v-c*t)*(u^2-w^2))
    + (u^2-w^2)*(v^2-t^2) := by
  unfold phase
  grind

/-- Determinant expanded along the sparse rows of the bordered
    Hessian at z=c=0, x=y=d=1, H=2, e=-1/(1+a^2).
    Every row is multiplied by 1+a^2. -/
def scaledDet (a : R) : R :=
  let b := 1+a^2
  (0:R)
    - (-2*b)*(-2*b)*(-4*b)*(2*b)*(4*a*b)*(4*a*b)*(4*b)
    - (-2*b)*(-2*b)*(2*b*(a^2-1))*(2*b)*(2*b*(a^2-1))*(-4)*(4*b)
    + (-2*b)*(-2*b)*(2*b*(a^2-1))*(2*b)*(4*a*b)*(-4*a)*(4*b)
    + (-2*b)*(-2*b)*(-4*a)*(2*b)*(2*b*(a^2-1))*(4*a*b)*(4*b)
    - (2-2*a^2)*(-2*b)*(2-2*a^2)*(-2*b)*(4*a*b)*(4*a*b)*(4*b)
    + (2-2*a^2)*(-2*b)*(4-4*b)*(2*b)*(4*a*b)*(4*a*b)*(4*b)
    - (2-2*a^2)*(-2*b)*(2*b*(a^2-1))*(-2*b)*(2*b^2)*(-4)*(4*b)
    + (2-2*a^2)*(-2*b)*(2*b*(a^2-1))*(-2*b)*(4*a*b)*(-4*a)*(4*b)
    + (2-2*a^2)*(-2*b)*(-4*a)*(-2*b)*(2*b^2)*(4*a*b)*(4*b)
    - (2*b)*(-2*b)*(-4*b)*(-2*b)*(4*a*b)*(4*a*b)*(4*b)
    - (2*b)*(-2*b)*(2*b*(a^2-1))*(-2*b)*(2*b*(a^2-1))*(-4)*(4*b)
    + (2*b)*(-2*b)*(2*b*(a^2-1))*(-2*b)*(4*a*b)*(-4*a)*(4*b)
    + (2*b)*(-2*b)*(-4*a)*(-2*b)*(2*b*(a^2-1))*(4*a*b)*(4*b)
    + (2*b)*(4)*(-4*b)*(2*b)*(4*a*b)*(4*a*b)*(4*b)
    + (2*b)*(4)*(2*b*(a^2-1))*(2*b)*(2*b*(a^2-1))*(-4)*(4*b)
    - (2*b)*(4)*(2*b*(a^2-1))*(2*b)*(4*a*b)*(-4*a)*(4*b)
    - (2*b)*(4)*(-4*a)*(2*b)*(2*b*(a^2-1))*(4*a*b)*(4*b)
    + (2*b)*(4-4*b)*(2-2*a^2)*(-2*b)*(4*a*b)*(4*a*b)*(4*b)
    - (2*b)*(4-4*b)*(4-4*b)*(2*b)*(4*a*b)*(4*a*b)*(4*b)
    + (2*b)*(4-4*b)*(2*b*(a^2-1))*(-2*b)*(2*b^2)*(-4)*(4*b)
    - (2*b)*(4-4*b)*(2*b*(a^2-1))*(-2*b)*(4*a*b)*(-4*a)*(4*b)
    - (2*b)*(4-4*b)*(-4*a)*(-2*b)*(2*b^2)*(4*a*b)*(4*b)
    - (2*b^2)*(-2*b)*(2-2*a^2)*(-2*b)*(2*b*(a^2-1))*(-4)*(4*b)
    + (2*b^2)*(-2*b)*(2-2*a^2)*(-2*b)*(4*a*b)*(-4*a)*(4*b)
    + (2*b^2)*(-2*b)*(4-4*b)*(2*b)*(2*b*(a^2-1))*(-4)*(4*b)
    - (2*b^2)*(-2*b)*(4-4*b)*(2*b)*(4*a*b)*(-4*a)*(4*b)
    + (2*b^2)*(-2*b)*(-4*b)*(-2*b)*(2*b^2)*(-4)*(4*b)
    - (2*b^2)*(-2*b)*(-4*b)*(-2*b)*(4*a*b)*(-4*a)*(4*b)
    - (2*b^2)*(-2*b)*(-4*a)*(-2*b)*(2*b^2)*(-4*a)*(4*b)
    + (2*b^2)*(-2*b)*(-4*a)*(-2*b)*(2*b*(a^2-1))*(-4*a)*(4*b)
    + (-4*a)*(-2*b)*(2-2*a^2)*(-2*b)*(2*b*(a^2-1))*(4*a*b)*(4*b)
    - (-4*a)*(-2*b)*(4-4*b)*(2*b)*(2*b*(a^2-1))*(4*a*b)*(4*b)
    - (-4*a)*(-2*b)*(-4*b)*(-2*b)*(2*b^2)*(4*a*b)*(4*b)
    + (-4*a)*(-2*b)*(2*b*(a^2-1))*(-2*b)*(2*b^2)*(-4*a)*(4*b)
    - (-4*a)*(-2*b)*(2*b*(a^2-1))*(-2*b)*(2*b*(a^2-1))*(-4*a)*(4*b)

theorem determinant_factor (a : R) :
    scaledDet a = -2048*a^2*(a^2-1)^2*(1+a^2)^5 := by
  unfold scaledDet
  dsimp
  grind

theorem nonzero_slope : (-2048 : Int) % 3 = 1 := by decide +kernel

/-- The two products of a square difference force one of the root balls. -/
theorem square_fiber (k r x y : Nat) (hr : 2*r < k)
    (h : k ≤ x+y) (p : min x y ≤ r) : k-r ≤ x ∨ k-r ≤ y := by
  omega

theorem fiber_cost (k r : Nat) (hr : 2*r < k) : r + (k-r) = k := by
  omega

/-- r counts the last equation index, m the old prefix length,
    J the common number of high digits and M the first free index. -/
theorem normal_indices (h i j : Nat) (hh : 40 ≤ h)
    (hi : 17*h ≤ 10*i) (hi' : i ≤ 2*h) (hj : j ≤ 3*(h-i/2)) :
    let J := h-i/2
    let r := i-i/2-1
    let m := i-h-1
    let M := i-h-j
    m+J=r ∧ 3*J ≤ m+1 ∧ J ≤ M ∧ j+M=m+1 ∧
      M+J+j=r+1 ∧ 2*M ≥ M+J ∧ r ≤ i/2 ∧ i-r > r ∧ r ≤ h := by
  dsimp
  omega

theorem free_prefix (m j J : Nat) (hj : j ≤ 3*J) (h : 4*J ≤ m+1) :
    m+1-j ≥ J ∧ 2*(m+1-j) ≥ m+1-j+J := by
  omega

theorem lost_rows (m j J : Nat) (hj : j ≤ m+1) :
    let M := m+1-j
    let N := m+1+J
    min (m+1) (M+J)-M = min j J ∧
      N-max (M+J) (m+1) = min j J := by
  dsimp
  omega

theorem joint_cost (J c loss : Nat) (h : c ≤ J) (hl : loss ≤ J) :
    (7*J-2*c-loss)+2*c+loss=7*J := by
  omega

theorem long_prefix (J j : Nat) (h : 3*J ≤ j) : 7*J ≤ 4*J+j := by
  omega

theorem stationary_count (h i : Nat) (hi : h < i)
    (A : Int) (ha : A ≤ (i : Int)-7*(↑(h-i/2) : Int)-(↑(i-h-1) : Int)) :
    2*A ≤ 7*(i : Int)-12*h+2 := by
  omega

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem high_mixed (s i K w u : R)
    (total : s=i+w) (hK : 2*K ≤ 7*i-12+6*w)
    (mix : 4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 2*K+2*w+s-2) :
    4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 8*s+w-14 := by
  grind

theorem high_pure (s K u : R) (hs : 17 ≤ 10*s)
    (hK : 2*K ≤ 7*s-12)
    (mix : 4*u ≤ 2*(s-3) ∨ 4*u ≤ 2*K+s-2) :
    4*u ≤ 8*s-14 := by
  grind

theorem top_union (s u : R) (ht : 4*s < 7)
    (h : (10*s ≤ 17 ∧ (4*u ≤ 3*s-6 ∨ 4*u ≤ 7*s-12)) ∨
       (17 ≤ 10*s ∧ 4*u ≤ 8*s-14)) : u < 0 := by
  grind

end AffineShiftedStrip.CartierDeletion
