import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace TernarySignedDeletion
open Std Lean.Grind

/-- At a finite place the two masks can meet and the target can have any depth. -/
theorem overlap (t a b c : Nat) :
    min t (max c a) + min t (max c b) + min t (max a b) ≤
    2 * min t (max c (max a b)) + min (max a b) c + min a b := by
  omega

theorem common_mask (t m c : Nat) :
    max t m = t + (m - min t m) ∧
    min (max t m) c ≤ min t (max c m) + (m - min t m) ∧
    m - min m c ≤ max t m - min (max t m) c := by
  omega

/-- If both conductors contain the common record, a drop in the difference
    also decreases its maximum possible length. -/
theorem common_difference (a b t m : Nat) (ha : m ≤ a) (hb : m ≤ b)
    (ht : t ≤ max a b) :
    t + 2*m ≤ a + b + min t m := by
  omega

theorem union_depth (a b t : Nat) (h : max a b = max t a)
    (h' : max a b = max t b) :
    (max a b - a) + (max a b - t) + min a (min b t) = b := by
  omega

theorem half_cost (v w r f : Nat) (h : v + w + r = f) (v' w' : Nat)
    (hv : 2*v' ≤ v) (hw : 2*w' ≤ w) :
    f ≤ r + 2*((v-v') + (w-w')) := by
  omega

/-- Depths are doubled here, so odd exponents and the zero class need no rounding. -/
theorem square_row (v t y : Nat) (ht : 2*t ≤ v) :
    2*t + min (v-2*t) (2*y) ≤ v ∧
    2*t + min (v-2*t) (2*y) ≤ 2*t + 2*y := by
  omega

theorem odd_terminal (e v t : Nat) (h : v = 2*e+1) (ht : e ≤ t) :
    (t = e ∧ v - 2*t = 1) ∨ v ≤ t + e := by
  omega

/-- In the low-high split the last shift preserves the valuation of a.
    The odd terminal layer is treated separately. -/
theorem active_shift (v e t w : Nat) (he : 2*e < v)
    (ht : t ≤ e) (hs : t < e ∨ 2*e+2 ≤ v)
    (hw : 2*w ≤ e-t) (hw' : e-t < 2*w+2) :
    t < v-e-1 ∧ e < t+2*(w+1) ∧ v ≤ 2*(v-e-1)+2*(w+1) ∧
    2*w < v-2*t ∧ t+2*w ≤ e := by
  omega

theorem high_shift (v e t : Nat) (he : 2*e+2 ≤ v)
    (ht : e < t) (hcap : 2*t ≤ v+1) :
    t ≤ v-e-1 ∧ v ≤ t+(v-e-1) ∧ v ≤ 2*(v-e-1) := by
  omega

/-- Exponents for the two second moments. C is twice the capped depth of c. -/
theorem two_sides (v e t w C : Nat) (hw : t+2*w ≤ e)
    (low full : Int)
    (hl : low ≤ -4*(v:Int)+2*t+2*w+min C (2*w))
    (hf : full ≤ -4*(v:Int)+2*t+2*C) :
    low+full ≤ -8*(v:Int)+4*e+2*C := by
  omega

theorem depth_refund (v e : Nat) (u : Int)
    (h : (2*e < v ∧ u ≤ -4*(v:Int)+2*e) ∨
         (v ≤ 2*e ∧ u ≤ -3*(v:Int))) :
    u - 2*e ≤ -4*(v:Int) := by
  omega

theorem dual_orientation (v a c : Nat) (ha : a ≤ v) (hc : c ≤ v) :
    v ≤ (v-a)+c ∨ v ≤ (v-c)+a := by
  omega

theorem mask_cost (b z g l p : Nat) (hz : z ≤ 2*(g+l+p)) (hb : z ≤ 2*b) :
    z ≤ b + g + l + p := by
  omega

/-- Count free high digits forcing positive-index gradient equations. -/
theorem top_digits (i h : Nat) (hi : i ≤ 2*h) :
    2*h ≤ 2*(min h (i-1) - i/2) + i + 2*(h-i) + 2 := by
  omega

variable {R : Type} [CommRing R]

theorem mask_phase (H x y a c : R) :
    (H-(x+a)*(y-c))*(H-(x-a)*(y+c)) -
    (H-(x+a)*(y+c))*(H-(x-a)*(y-c)) = 4*H*a*c := by
  grind

theorem stationary_pair (H y c m n : R) (h₁ : m*(y+c)=H) (h₂ : n*(y-c)=H) :
    H*(y-c)-(y^2-c^2)*n = -(2*H*c) ∧
    H*(y+c)-(y^2-c^2)*m = 2*H*c := by
  constructor
  · have h := congrArg (fun u => (y+c)*u) h₂
    grind
  · have h := congrArg (fun u => (y-c)*u) h₁
    grind

theorem singular_pair (H y c r r' : R)
    (hr : r = H*(y-c)) (hr' : r' = H*(y+c)) :
    r+r' = 2*H*y := by
  grind

theorem residue_test (domain : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (H c r u : R) (hc : 2*H*c ≠ 0)
    (h₁ : r * (u-2*H*c) = 0) (h₂ : (r+2*H*c)*u = 0) :
    r+u = 0 := by
  rcases domain _ _ h₁ with h | h <;> rcases domain _ _ h₂ with k | k <;> grind
end TernarySignedDeletion
