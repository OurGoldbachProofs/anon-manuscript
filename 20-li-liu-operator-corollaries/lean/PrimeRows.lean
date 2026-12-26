import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeRows

theorem rowPolarization (u v x y : ℝ) :
    u*(1+x)*(v*(1+y)) + u*(1-x)*(v*(1-y)) - 2*u*v = 2*u*v*x*y := by
  ring

theorem positiveSupport (u b : ℝ) (hu : 0 < u) (hb : |b| ≤ 1/2) :
    0 < u * (1+b) ∧ u * (1+b) ≤ 3*u/2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  constructor <;> nlinarith

theorem oddGain (p q a e : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x y : ℝ) (hx : a-e ≤ x) (hy : y ≤ -a+e) :
    (p+q)*a - (p+q)*e ≤ p*x - q*y := by
  nlinarith

theorem selection (n s g b : ℝ) (h : 2*b*n ≤ s) (upper : s ≤ b*n+g) :
    b*n ≤ g := by linarith

theorem cappedLayer (N B D t : ℝ) (h : N ≤ D*(1+B/t))
    (ht : 0 < t) (hb : t ≤ B) (hd : 0 ≤ D) :
    t*N ≤ 2*D*B := by
  calc
    t*N ≤ t*(D*(1+B/t)) := mul_le_mul_of_nonneg_left h ht.le
    _ = D*(t+B) := by field_simp
    _ ≤ 2*D*B := by nlinarith

theorem deletionExponents (r : ℝ) (hr : r ≤ 1/3) :
    r - 2/3 ≤ -1/3 ∧ 2/3 + 1/20 < (82:ℝ)/100 ∧
      7/6 - 23/80 < (9:ℝ)/10 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem liftingRange (l h d : ℝ) (hl : l ≤ 537/10000)
    (hh : h ≤ 3/1000+l) (hd : 1/2-l-1/10000 ≤ d) :
    2*h+2*l-d/2 ≤ -(23:ℝ)/10000 := by linarith

theorem oldRange (l : ℝ) (hl : l ≤ 23/1000) :
    2*(3/1000+l)+6*l-476/2000 ≤ -48/1000 := by linarith

theorem markerVariance (l : ℝ) (hl : 3/1000 ≤ l) :
    (1/2-l+1/10000)-498/1000 ≤ -(9:ℝ)/10000 := by linarith

theorem highGridCost (r : ℝ) (hr : 1/3 ≤ r) :
    1-r ≤ 2/3 ∧ (2:ℝ)-2/3 = 4/3 := by constructor <;> linarith

end PrimeRows
#print axioms PrimeRows.rowPolarization
#print axioms PrimeRows.positiveSupport
#print axioms PrimeRows.oddGain
#print axioms PrimeRows.selection
#print axioms PrimeRows.cappedLayer
#print axioms PrimeRows.deletionExponents
#print axioms PrimeRows.liftingRange
#print axioms PrimeRows.oldRange
#print axioms PrimeRows.markerVariance
#print axioms PrimeRows.highGridCost
