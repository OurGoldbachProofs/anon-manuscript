import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MultiModulus

/-- A cutoff hiding three small primes forces a positive composite reading. -/
theorem hiddenTriple (a z : ℚ) (ha : 6/7 < a) (hu : a < 1) (hz : 2-2*a < z) :
    ∃ x p : ℚ, 0 < x ∧ x < z ∧ 3*x < a ∧ 3*x+2*p = 2 ∧
      p+x < a ∧ 2-a < p+2*x ∧ 2-a < 2*p ∧ x < p := by
  have t : 2-2*a < min z (a/3) := lt_min hz (by linarith)
  obtain ⟨x,hx,hy⟩ := exists_between t
  rcases lt_min_iff.mp hy with ⟨h1,h2⟩
  refine ⟨x,(2-3*x)/2,?_,h1,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem hiddenReading (v w : ℝ) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    4 ≤ 1-(3+v+w)+(3+3*v+3*w)-1 := by linarith

/-- A surviving divisor crossing is a split, hence contains no tiny prime
    when every smaller split factor is at least B. -/
theorem crossingPrime (p d A B X Z n : ℝ) (hp : 0 < p) (hd : 0 < d)
    (ha : d < A) (hz : p < Z) (scale : A*Z*A = X)
    (large : X ≤ n) (cross : A ≤ p*d)
    (minimal : ∀ u : ℝ, u = p*d → A ≤ u → u*A ≤ n → B ≤ u) :
    B < p*A := by
  have hA := lt_trans hd ha
  have h1 : p*d < p*A := mul_lt_mul_of_pos_left ha hp
  have h2 : p*d < A*Z := h1.trans (by rw [mul_comm p]; exact mul_lt_mul_of_pos_left hz hA)
  have h3 : p*d*A ≤ n := (mul_lt_mul_of_pos_right h2 hA).le.trans (scale.le.trans large)
  exact lt_of_le_of_lt (minimal (p*d) rfl cross h3) h1

theorem roughCap : (1:ℕ)+10+45+5*120 = 656 := by decide +kernel

/-- Floor discrepancy, lcm product and number of dyadic scales. -/
theorem sieveExponents :
    (1:ℚ)-1/3 < 17/25 ∧
    1-(99/100)/2+1/6 < (17:ℚ)/25 ∧
    (1+2/7)/2 < (17:ℚ)/25 ∧
    17/25+2/7 < (49:ℚ)/50 ∧
    1-1/100-113/125 > (1:ℚ)/21 := by decide +kernel

structure TopBudget (s t mass eta err : ℝ) : Prop where
  short : |s| ≤ 2*656*1764*eta*mass + err
  long : |t| ≤ 2*656*1764*eta*mass + err

/-- Finite form, with both error terms outside the normalized mass. -/
theorem shortenBoth (s t mass eta err short rest : ℝ)
    (budget : TopBudget s t mass eta err) (hw : 0 ≤ mass)
    (he : eta ≤ 1/10000000000)
    (lower : 59/50000*mass-(rest+(s-t))-err ≤ short) :
    17/25000*mass-rest-3*err ≤ short := by
  have hs := (abs_le.mp budget.short).2
  have ht := (abs_le.mp budget.long).1
  linarith only [lower, hs, ht, hw, mul_le_mul_of_nonneg_right he hw]

end MultiModulus
#print axioms MultiModulus.hiddenTriple
#print axioms MultiModulus.hiddenReading
#print axioms MultiModulus.crossingPrime
#print axioms MultiModulus.roughCap
#print axioms MultiModulus.sieveExponents
#print axioms MultiModulus.shortenBoth
