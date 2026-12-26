import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BinaryLayerSub

theorem disjoint_large (a b c : ℝ) (h : a+b+c=1) (ha : 422/1000 < a)
    (hc : 16/100 ≤ c) : b < 422/1000 := by linarith

theorem pair_split (s : ℝ) (h : s < 1/2) :
    (if s < 422/1000 then (2:ℝ)/5 else 0) +
    (if 1-s < 578/1000 then (1:ℝ) else 0) ≤ 1 := by
  split_ifs <;> linarith

theorem four_large (a b c d : ℝ) (h : a+b+c+d=1)
    (ha : 1/2 < a) (hd : 16/100 ≤ d) : b+c < 422/1000 := by linarith

theorem five_factors (u v w : ℕ) (hs : u+v ≤ 10) (hc : v ≤ w) :
    2*u+5*v ≤ 20+3*w := by omega

theorem six_factors (u w : ℕ) (hs : u ≤ 15) (hc : 10 ≤ w) :
    2*u ≤ 25+3*w := by omega

theorem positive_mass (a b c d : ℚ) (ha : a ≤ 88738/100000)
    (hb : b ≤ 7613/100000) (hc : c ≤ 2355/100000) (hd : d ≤ 1/1000000) :
    12/1000 < 1-a-b-c-d := by linarith

/-- Once the entropy term is bounded by a supporting line, all moments are covered. -/
theorem pressure_dual (r C t z y b cost ent P : ℝ)
    (hc : C*cost < 1) (hp : 0 ≤ cost)
    (ht : t ≤ C*r) (he : ent ≤ t*cost+z*y)
    (hl : z*y-b ≤ P) (hr : r ≤ ent-P) :
    r ≤ b/(1-C*cost) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-C*cost)]
  nlinarith only [he, hl, hr, mul_le_mul_of_nonneg_right ht hp]

theorem short_crossing (a b : ℝ)
    (hs : a < 1/1000) (hp : b ≤ 16/100) (hc : 1/1000 ≤ a+b) :
    1/1000 ≤ a+b ∧ a+b < 161/1000 := by constructor <;> linarith

theorem flat_margin (r i : ℝ) (hr : r ≤ 579/1000) (hi : 1611/10000 < i) :
    2*r-i < 1 ∧ 2*(1-425/1000)-i < 1 := by constructor <;> linarith

end BinaryLayerSub
#print axioms BinaryLayerSub.disjoint_large
#print axioms BinaryLayerSub.pair_split
#print axioms BinaryLayerSub.four_large
#print axioms BinaryLayerSub.five_factors
#print axioms BinaryLayerSub.six_factors
#print axioms BinaryLayerSub.positive_mass
#print axioms BinaryLayerSub.pressure_dual
#print axioms BinaryLayerSub.short_crossing
#print axioms BinaryLayerSub.flat_margin
