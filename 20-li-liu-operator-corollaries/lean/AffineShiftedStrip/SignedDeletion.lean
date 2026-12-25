import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace AffineShiftedStrip.Deletion
open Std Lean.Grind

variable {R : Type} [CommRing R]

/-- Two orientations at a repeated prime. The two binary indicators
    measure whether the two half differences are units. -/
theorem gain_swap (u v w : R) :
    w * u + w * (1 - v) + (w * v + w * (1 - u)) = 2 * w := by
  grind

/-- Local depths. A prime belonging to both masks costs at most its doubled depth. -/
theorem overlap (t a b c z r d e g i : Nat)
    (hz : z = min t (max a b)) (hr : r = min t (max c (max a b)))
    (hd : d = min t (max c a)) (he : e = min t (max c b))
    (hg : g = min (max a b) c) (hi : i = min a b) :
    d + e + z ≤ 2 * r + g + i := by
  omega

/-- Valuations in the internal prime-power correlation. The last inequality
    pays the local loss using the number of lifts of the axis character. -/
theorem twist_depth (v e t w : Nat) (hv : 2 ≤ v) (he : 4*e < v)
    (ht : t ≤ e) (hw : 2*w ≤ e-t) (hw' : e-t < 2*w+2) :
    2*e+2 ≤ v ∧ t < v-e-1 ∧ e < t+2*(w+1) ∧ 2*w < v-2*t ∧
    t+w ≤ e ∧ 7*v+4*e ≥ 7*v+2*(t+w) := by
  omega

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem short_budget (x u b z L c : R)
    (hx : 151*x + 20000*c ≤ 17) (hc : 0 < c) (hz : z ≤ L)
    (screen : 4*b + L ≤ 4*x + 2*z + 4*c)
    (mass : 12*u ≤ 15*x - 1 - 2*b - z - 2*L)
    (size : 8*u ≤ -2 + 14*x + 2*b + L) :
    u ≤ -c := by
  grind

/-- A row and a column long path must both pay their endpoint mass costs.
    The common edge set is then sparse. -/
theorem long_budget (x u b z L l j k P Q m w c : R)
    (hz : z ≤ L)
    (screen : 4*b + L ≤ 4*x + 2*z + 4*c)
    (rows : 3*w ≤ 4*x - 6*b - P + 2*j)
    (cols : 3*w ≤ 4*x - 6*b - Q + 2*k)
    (multiplicity : m ≤ 2*x + 2*l + L)
    (energy : 4*u ≤ 4*b + 2*w + 4*x - 2*l - L)
    (edge : 2*u ≤ 3*b + w - 3 + 3*x + L + P + Q - 2*j - 2*k + m) :
    48*u ≤ 96*x - 12 - 12*l - L + 4*c := by
  grind

/-- Each orientation has a dominant bucket. The same dyadic edge set
    is used in both orientations. -/
theorem signed_block (x u b z L l j k P Q m w c : R)
    (hx : 151*x + 20000*c ≤ 17) (hc : 0 < c)
    (hl : 0 ≤ l) (hz : z ≤ L) (hL : 0 ≤ L)
    (screen : 4*b + L ≤ 4*x + 2*z + 4*c)
    (rows : (12*u ≤ 15*x - 1 - 2*b - z - 2*L ∧ 8*u ≤ -2 + 14*x + 2*b + L)
         ∨ 3*w ≤ 4*x - 6*b - P + 2*j)
    (cols : (12*u ≤ 15*x - 1 - 2*b - z - 2*L ∧ 8*u ≤ -2 + 14*x + 2*b + L)
         ∨ 3*w ≤ 4*x - 6*b - Q + 2*k)
    (multiplicity : m ≤ 2*x + 2*l + L)
    (energy : 4*u ≤ 4*b + 2*w + 4*x - 2*l - L)
    (edge : 2*u ≤ 3*b + w - 3 + 3*x + L + P + Q - 2*j - 2*k + m) :
    u ≤ -c := by
  rcases rows with h | r
  · exact short_budget x u b z L c hx hc hz screen h.1 h.2
  rcases cols with h | t
  · exact short_budget x u b z L c hx hc hz screen h.1 h.2
  have h := long_budget x u b z L l j k P Q m w c hz screen r t multiplicity energy edge
  grind

/-- The outer sieve for the exponents, with the capped geometric error. -/
theorem screening (x b z l r k c : R)
    (hx : 151*x + 20000*c ≤ 17) (hc : 0 < c)
    (hl : 0 ≤ l) (hz : z ≤ r) (hz' : z ≤ 2*b)
    (hk : 4*k ≥ 2 - 10*x + r ∨ r ≤ 2*k)
    (keep : 2*b + l + k ≤ 2*x + z + 2*c) :
    r ≤ 2*k ∧ 151*b < 34 ∧ b+l ≤ 2*x + 2*c ∧ 1+x+2*b+2*l < 2 := by
  grind

/-- Before separating the two geometric pieces. -/
theorem early_exit (x u b z L r k c : R)
    (hx : 151*x + 20000*c ≤ 17) (hc : 0 < c)
    (hb : 0 ≤ b) (hz : 0 ≤ z) (hr : r ≤ L) (hr' : 0 ≤ r)
    (hk : 4*k ≥ 2 - 10*x + r ∨ (2*k ≥ r + 2*x ∧ L ≥ r + 2*x) ∨
      (2*k = L ∧ (2 ≤ 5*L ∨ 2*x ≤ k)))
    (walk : 6*u ≤ 10*x - 1 - 3*k ∨
        12*u ≤ 15*x - 1 - 2*b - z + 2*r - 6*k - L) :
    u ≤ -c := by
  grind

/-- The exceptional geometric piece uses only its total energy. -/
theorem zero_piece (x u L r c : R)
    (hx : 151*x + 20000*c ≤ 17) (hc : 0 < c) (hr : r ≤ L) (hl : 5*L ≤ 2)
    (walk : 6*u ≤ 4*x - 1 ∨ 12*u ≤ 3*x - 1 + 2*r - L) :
    u ≤ -c := by
  grind

/-- The short-path exponent inequalities have a common equality case. -/
theorem endpoint : ∃ x b z L : Rat,
    151*x = 17 ∧ z = L ∧ 4*b+L = 4*x+2*z ∧
    15*x-1-2*b-z-2*L = 0 ∧ -2+14*x+2*b+L = 0 := by
  exact ⟨17/151, 22/151, 20/151, 20/151, by decide +kernel⟩

/-- Dual certificate for the short paths. -/
theorem short_dual (x u b z L c : R) (hz : z ≤ L)
    (screen : 4*b + L ≤ 4*x + 2*z + 4*c)
    (mass : 12*u ≤ 15*x - 1 - 2*b - z - 2*L)
    (size : 8*u ≤ -2 + 14*x + 2*b + L) :
    92*u ≤ 151*x - 17 + 8*c := by
  grind

/-- Relaxing the short block permits no improvement at the endpoint.
    A zero-gain optimizer is unique. -/
theorem tight (x u b z L : R) (hz : z ≤ L)
    (screen : 4*b + L ≤ 4*x + 2*z)
    (mass : 12*u ≤ 15*x - 1 - 2*b - z - 2*L)
    (size : 8*u ≤ -2 + 14*x + 2*b + L)
    (hu : 0 ≤ u) (hx : 151*x ≤ 17) :
    u = 0 ∧ 151*x = 17 ∧ 151*b = 22 ∧ 151*z = 20 ∧ 151*L = 20 := by
  grind

/-- The signed cardinality exponent approaches 336/151. -/
theorem cardinalities : 2*(1 + 17/151 : Rat) = 336/151 ∧
    (336/151 : Rat) > 11/5 ∧ (11/5 : Rat) > 24/11 ∧
    (1/10 : Rat) < 14/125 ∧ (14/125 : Rat) < 17/151 := by
  decide +kernel

end AffineShiftedStrip.Deletion
