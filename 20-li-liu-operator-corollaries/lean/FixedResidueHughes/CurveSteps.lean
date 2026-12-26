import FixedResidueHughes.JointCritical

namespace FixedResidueHughes

/-- A remaining bad prime is replaced by a unit multiplier. Its two
reciprocal branches have no pole over infinity. -/
theorem coverAffine {K : Type} [Field K] (x : K) :
    (∃ y, x*y = 1) ∨ (∃ y, (x-1)*y = 1) := by
  by_cases h : x = 0
  · exact Or.inr ⟨-1, by rw [h]; ring⟩
  · exact Or.inl ⟨x⁻¹, mul_inv_cancel₀ h⟩

theorem disjointPoles {K : Type} [Field K] (x a b e : K)
    (h : e ≠ b-a) (hx : x=a) : x+e ≠ b := by
  intro he
  apply h
  linear_combination he-hx

theorem deletionRange (t a s : ℚ) (h : a+2*s < t) :
    ∃ b, 2*s < b ∧ b < t-a := by
  exact ⟨(2*s+t-a)/2, by constructor <;> linarith⟩

theorem transformCondition (m t s : ℚ) :
    s < min (m/2) t ↔ s < m/2 ∧ s+m/2-t < m/2 := by
  rw [lt_min_iff]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def admissibleSlope (a b : ℚ) : Prop := 0 ≤ b ∧ 2*b ≤ a ∧ a-b ≤ 1/2

theorem transformSlope (a b : ℚ) (h : admissibleSlope a b) :
    admissibleSlope (1-a) (1/2+b-a) := by
  unfold admissibleSlope at *
  obtain ⟨_,_,_⟩ := h
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem differenceSlope (a b : ℚ) (h : admissibleSlope a b) :
    admissibleSlope ((a+b)/(2+2*b)) (b/(2+2*b)) := by
  unfold admissibleSlope at *
  obtain ⟨hb,_,_⟩ := h
  have hp : 0 < 2+2*b := by linarith
  refine ⟨div_nonneg hb hp.le,?_,?_⟩
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
    linarith
  · rw [← sub_div, div_le_iff₀ hp]
    linarith

theorem differenceProjection (m t s h a b : ℚ) (hb : 0 ≤ b)
    (hs : h+2*s < t) (he : 2*s < a*t-b*(m-h)) :
    s < ((a+b)*t-b*m)/(2+2*b) := by
  rw [lt_div_iff₀ (by linarith : 0 < 2+2*b)]
  linarith [mul_le_mul_of_nonneg_left hs.le hb]

theorem transformProjection (m t s a b : ℚ) :
    s+m/2-t < a*(m-t)-b*m ↔ s < (1-a)*t-(1/2+b-a)*m := by
  constructor <;> intro h <;> linarith

theorem slopeMotion (m t s a b e : ℚ)
    (h : admissibleSlope a b) (he : 0 ≤ e) (hc : a*t-b*m ≤ s) :
    a*(t+2*e)-b*(m+2*e) ≤ s+e := by
  linarith [mul_le_mul_of_nonneg_right h.2.2 he]

theorem oldOrderBarriers :
    (9:ℚ)/184 < 4893/100000 ∧ (17:ℚ)/1772 < 1919/200000 ∧
    (225:ℚ)/11 < 25 ∧ (165:ℚ)/47 < 5 := by norm_num

end FixedResidueHughes
