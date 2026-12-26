import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace AffineShiftedStrip.CartierDeletion
open Std Lean.Grind

/-- The last active index of the high-digit equations is i-h.
    r-j is a real low digit for each of the two half differences. -/
theorem high_indices (h i j r : Nat) (hi : h < i) (ht : i ≤ 2*h)
    (hj : 1 ≤ j) (hm : j ≤ i-h-1)
    (hr : i-h ≤ r) (hr' : r ≤ i-i/2-1) :
    i/2 < i-r ∧ i-r ≤ h ∧ 1 ≤ r-j ∧ r-j < i/2 ∧
    i-h ≤ i/2 ∧ i < 2*(i/2+1) := by
  omega

theorem high_length (h i : Nat) (hi : h < i) (ht : i ≤ 2*h) :
    (i-i/2)-(i-h)=h-i/2 ∧
    4*(h-i/2)+2*(i-h-1)+2 ≥ 2*h ∧
    6*(h-i/2)+(i-h-1)+2*i+1 ≥ 5*h := by
  omega

/-- Count the two branches after summing over bottom characters. -/
theorem prefix_count (h i : Nat) (hi : h < i)
    (A : Int) (hA : A ≤ (i : Int)-4*(↑(h-i/2) : Int)-2*(↑(i-h-1) : Int) ∨
                    A ≤ (i : Int)-6*(↑(h-i/2) : Int)-(↑(i-h-1) : Int)) :
    A ≤ (i : Int)-2*h+2 ∨ A ≤ 3*(i : Int)-5*h+1 := by
  omega

variable {R : Type} [CommRing R]

def phase (x y a c H : R) := (x^2-a^2)*(y^2-c^2)-2*H*x*y

theorem split_phase (x y u v a c H : R) :
    phase x y a c H - phase u v a c H =
      (x*y-u*v)*(x*y+u*v-2*H)-a^2*(y-v)*(y+v)-c^2*(x-u)*(x+u) := by
  unfold phase
  grind

/-- On a high-digit ideal, pairwise products are zero. -/
theorem high_linear (x y a c H dx dy da dc : R)
    (hx : dx*dx=0) (hy : dy*dy=0) (ha : da*da=0) (hc : dc*dc=0)
    (hxy : dx*dy=0) (hxc : dx*dc=0) (hay : da*dy=0) (hac : da*dc=0) :
    phase (x+dx) (y+dy) (a+da) (c+dc) H =
    phase x y a c H + 2*(x*(y^2-c^2)-H*y)*dx + 2*(y*(x^2-a^2)-H*x)*dy -
       2*a*(y^2-c^2)*da - 2*c*(x^2-a^2)*dc := by
  unfold phase
  grind

/-- The quadratic coefficient of the one-step stationary equation. -/
theorem gradient_change (x y a c H dx dy da dc : R) :
    (x+dx)*((y+dy)^2-(c+dc)^2)-H*(y+dy)-(x*(y^2-c^2)-H*y) =
      (y^2-c^2)*dx+(2*x*y-H)*dy-2*x*c*dc+
      x*(dy^2-dc^2)+dx*(2*y*dy-2*c*dc+dy^2-dc^2) ∧
    (y+dy)*((x+dx)^2-(a+da)^2)-H*(x+dx)-(y*(x^2-a^2)-H*x) =
      (x^2-a^2)*dy+(2*y*x-H)*dx-2*y*a*da+
      y*(dx^2-da^2)+dy*(2*x*dx-2*a*da+dx^2-da^2) := by
  grind

theorem first_difference (no : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (u v : R) (hu : u ≠ 0 ∨ v ≠ 0) (two : (2:R) ≠ 0)
    (eq : (-2)*(u+v)=0) : 2*u ≠ 0 ∧ 2*v ≠ 0 := by
  have h : 2*(u+v)=0 := by grind
  have h' := no _ _ h
  have hh := no 2 u
  have hk := no 2 v
  grind

theorem triangular_pair (no : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (a b x y x' y' u v : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (e₁ : a*x+u=0) (e₂ : a*x'+u=0) (e₃ : b*y+v=0) (e₄ : b*y'+v=0) :
    x=x' ∧ y=y' := by
  have p := no a (x-x') (by grind)
  have q := no b (y-y') (by grind)
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- K is the geometric square exponent before the midpoint mask expense. -/
def Top (i K w : R) : Prop :=
  (i ≤ 1 ∧ K ≤ -i+3*w) ∨ (1 ≤ i ∧ (K ≤ i-2+3*w ∨ K ≤ 3*i-5+3*w))

theorem top_mixed (s K w b j k z l r q2 u : R)
    (hs : 1 ≤ s)
    (hb : 0 ≤ b) (hl : 0 ≤ l) (hz : z ≤ w)
    (hr : r ≤ 2*k) (hjk : b ≤ j+k)
    (cases' : 2*u ≤ s+w-3 ∨ 2*u ≤ K-1-2*b+z ∨
      (2 ≤ s+4*b ∧ 2*u ≤ K+z-2*b-l) ∨
      (q2 ≤ -4*j-2+2*l-6*k+s+r+2*w ∧ 4*u ≤ 4*b+q2+2*(K-l))) :
    4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 2*K+2*w+s-2 := by
  grind

theorem top_range (s i K w u ρ : R)
    (hs : 1 ≤ s) (hw : 0 ≤ w) (total : s=i+w)
    (top : Top i K w)
    (mix : 4*u ≤ 2*(s+w-3) ∨ 4*u ≤ 2*K+2*w+s-2)
    (range : ρ ≤ 2*(3-s-w) ∧ ρ ≤ 2-s+2*i-8*w ∧
      ρ ≤ 6-s-2*i-8*w ∧ ρ ≤ 12-s-6*i-8*w) :
    4*u ≤ -ρ := by
  unfold Top at top
  grind

theorem pure_top (s K u : R) (hs : 1 ≤ s)
    (top : Top s K 0)
    (mix : 4*u ≤ 2*(s-3) ∨ 4*u ≤ 2*K+s-2) :
    4*u ≤ 3*s-6 ∨ 4*u ≤ 7*s-12 := by
  unfold Top at top
  grind

end AffineShiftedStrip.CartierDeletion
