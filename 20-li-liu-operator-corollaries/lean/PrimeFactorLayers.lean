import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeFactorLayers

theorem forbiddenSum (p v u : ℝ) (hv : v ≤ 1/8) (hs : u+2*v ≤ 1/4)
    (hp : 1/2 < p) :
    u+2*v < min (p/2) (min (p-2*v) (1-4*v)) := by
  simp only [lt_min_iff]
  constructor
  · linarith
  constructor <;> linarith

theorem fourGroups (a b c d : ℝ) (ha : a ≤ 1/2) (hb : b ≤ 1/2)
    (hc : c ≤ 1/2) (hd : d ≤ 1/2) (h : a+b+c+d = 2) :
    a = 1/2 ∧ b = 1/2 ∧ c = 1/2 ∧ d = 1/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem fourPrimes (p t l : ℝ) (ht : 0 ≤ t) (h : 2+3*t ≤ 4*p+l) :
    1/4-l/8 ≤ p/2-t/10 ∧ 1/4-l/4 ≤ p-1/4-t/10 := by
  constructor <;> linarith

theorem smallestSlot (a w l : ℝ) (h : 4*(4/5-w) ≤ 2+3*a+l)
    (h' : 5*a ≤ 2+l) :
    -(2*l)/5 ≤ w ∧ -(4*w+l)/3 ≤ a-2/5 ∧ a-2/5 ≤ l/5 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem lastRotation (u w d s e p x z l : ℝ) (hl : 0 ≤ l)
    (hs : s ≤ u+l) (he : -l ≤ e) (hp : -l ≤ p) (hx : -l ≤ x)
    (hz : z ≤ w+l) (hd : -(4*w+l)/3 ≤ d) :
    -4/5+6*u+10*s-8*e-11*p-3*x+5*z+5*w/2-2*d ≤
      16*(u+w-1/20)-35*w/6+38*l := by
  linarith

theorem spectralCost (a b : ℝ) (ha : a+b ≤ -5/8) :
    (1+a+b)/2 ≤ 3/16 := by linarith

end PrimeFactorLayers
#print axioms PrimeFactorLayers.forbiddenSum
#print axioms PrimeFactorLayers.fourGroups
#print axioms PrimeFactorLayers.fourPrimes
#print axioms PrimeFactorLayers.smallestSlot
#print axioms PrimeFactorLayers.lastRotation
#print axioms PrimeFactorLayers.spectralCost
