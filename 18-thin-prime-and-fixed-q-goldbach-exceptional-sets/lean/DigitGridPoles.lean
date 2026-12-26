import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DigitGridPoles

/-- Loss in the two terms obtained by summing the dyadic occupancy bound.
The second term is the exceptional set of rational approximations. -/
theorem pole_exponents {d r width mass edge : ℝ}
    (h₁ : mass + edge > r + d) (h₂ : r + edge > 3 * d)
    (h₃ : width - mass < 2 * r + 2 * edge - 3 * d) :
    (width - d - mass) / 2 - edge < r - 2*d ∧
    (2*r - mass) / 2 - edge < r - 2*d := by
  constructor <;> linarith

/-- When the whole opposite side is kept, the length of the deleted
piece supplies the required gain. -/
theorem whole_side {d r width mass edge total removed gap : ℝ}
    (h₁ : width + gap + edge ≤ 1) (h₂ : gap > removed + d)
    (h₃ : total = edge + removed + mass)
    (h₄ : 1 - total + 2*d < 2*r + 2*edge) :
    width - mass < 2*r + 2*edge - 3*d := by
  linarith

/-- Choose a middle mass slightly below r-d. The other two masses
coincide. The test works in either orientation. -/
theorem choose_middle {a d r edge : ℝ}
    (h₁ : a+d < r)
    (h₃ : 1+4*d-4*edge < 5*r) (h₄ : r < 3*a+2*edge-3*d)
    (h₅ : r < 3*a+d) (h₆ : 0 ≤ d) :
    ∃ outer center : ℝ, 2*outer+center = 3*a ∧
      0 < outer ∧ outer < center ∧ center + d < r ∧
      edge + outer > d ∧ outer + center + edge > r + d ∧
      2*(3*r-2*d+edge) > 1-2*edge+center+d ∧
      outer+center+2*d < 3*r-2*d+edge := by
  let ε := min (r-a-d) ((3*a+2*edge-3*d-r)/2)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have hf : ε ≤ r-a-d := min_le_left _ _
  have hg : ε ≤ (3*a+2*edge-3*d-r)/2 := min_le_right _ _
  refine ⟨(3*a-r+d+ε/2)/2, r-d-ε/2, ?_⟩
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- If the middle segment is short, one of the long ends has a short
enough adjacent pair. -/
theorem choose_end {x y z e a c d t : ℝ}
    (ht : x+y+z+2*e ≤ 1) (hs : y ≤ c+d)
    (hl : a+d < x ∨ a+d < z)
    (h₁ : 2*t > 1-2*e+c+d) (h₂ : a+c+2*d < t) :
    (a+d < x ∧ y+z < t) ∨ (a+d < z ∧ x+y < t) := by
  by_cases h : y+z < t
  · by_cases g : a+d < x
    · exact Or.inl ⟨g,h⟩
    exact Or.inr ⟨hl.resolve_left g, by linarith⟩
  exact Or.inr ⟨by linarith, by linarith⟩

/-- Keep the amplitude loss in the high-level moment before interpolation. -/
theorem high_level {x u r : ℝ}
    (hx' : x ≤ 29/1000)
    (hr : 733/2000 ≤ r) (hr' : r ≤ 97/200)
    (h : x ≥ 1-2*r ∨ 2*(x+u) ≥ 6*r-1-x ∨ x+u ≥ 2*r-x ∨ 3*x+u ≥ 1) :
    599/1000 - x/2 ≤ x+u := by
  rcases h with h | h | h | h <;> linarith

theorem high_balance {x F ρ : ℝ} (hx : 0 ≤ x)
    (hf : 599/1000-x/2 ≤ F) (hp : ρ ≤ 3769393/100000000) :
    3/2 - x/2 - (1+F)/2 * (1-32/39) + 32/39 * (ρ-1) < 56692/100000 := by
  linarith

/-- Match two different lower to upper mass ratios. -/
theorem asymmetric_weights {L U l u : ℝ}
    (hu : 0 < u) (hU : 0 < U)
    (hd : (845/1000)*U < L) (ho : (155/1000)*u < l) :
    0 < L*u+U*l-U*u := by
  linarith only [mul_lt_mul_of_pos_right hd hu, mul_lt_mul_of_pos_left ho hU]

end DigitGridPoles

#print axioms DigitGridPoles.pole_exponents
#print axioms DigitGridPoles.whole_side
#print axioms DigitGridPoles.choose_middle
#print axioms DigitGridPoles.choose_end
#print axioms DigitGridPoles.high_level
#print axioms DigitGridPoles.high_balance
#print axioms DigitGridPoles.asymmetric_weights
