module
public import ArcSlope
public import WeightedBudget

@[expose] public section
namespace ArcIncidence

theorem mixed_mass {x u d t n F : ℝ}
    (count : n=1+x-u) (deficit : F=u+x+t-d) :
    (2-t)+(n-d)+2*(d+3-x-2)=5-F := by linarith

theorem saving {t : ℝ} (ht : 0 < t) (bound : t < 4/15) :
    0 < min (1/40-t/16) (1/15-t/4) ∧
    3/5+t/4+min (1/40-t/16) (1/15-t/4)=min (5/8+3*t/16) (2/3) := by
  constructor
  · exact lt_min (by linarith) (by linarith)
  · rcases le_total (1/40-t/16) (1/15-t/4) with h|h
    · rw [min_eq_left h, min_eq_left (by linarith : 5/8+3*t/16 ≤ 2/3)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith : 2/3 ≤ 5/8+3*t/16)]
      ring

/-- Full-family layer, including the model contribution and the saturation cap. -/
theorem central_count {β j m : ℝ} (hi : β ≤ 1)
    (targets : m ≤ 1)
    (bound : m+3*j ≤ β+max (1-min (5/8+3*j/8) (2/3)) j) :
    m+j ≤ 1+(8*β-5)/27 := by
  rcases le_max_iff.mp (show m+3*j-β ≤ _ by exact sub_le_iff_le_add'.mpr bound) with h|h
  · rcases le_total (5/8+3*j/8) (2/3) with h₁|h₁
    · rw [min_eq_left h₁] at h; linarith
    · rw [min_eq_right h₁] at h; linarith
  · linarith

theorem central_witness {β j : ℝ} (lo : 5/8 ≤ β) (hi : β ≤ 1)
    (hit : j=(8*β-5)/27) : 0 ≤ j ∧ j ≤ 1/9 ∧
    1+3*j = β+max (1-min (5/8+3*j/8) (2/3)) j := by
  rw [min_eq_left (show 5/8+3*j/8 ≤ 2/3 by linarith),
    max_eq_left (show j ≤ 1-(5/8+3*j/8) by linarith)]
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem wide_gap {β : ℝ} (hi : β ≤ 1) :
    (1+2*(β-3/5)/7)-(1+(8*β-5)/27)=(13-10*β)/945 ∧
    (13-10*β)/945 ≥ 1/315 := by constructor <;> linarith

theorem middle_gap {β : ℝ} (lo : 5/8 < β) :
    (1+(β-5/8)/3)-(1+(8*β-5)/27)=(β-5/8)/27 ∧ 0 < (β-5/8)/27 := by
  constructor <;> linarith

theorem narrow_prefix {s m C C' β β' : ℝ}
    (cap : C' ≤ C) (size : C+β < m)
    (prefix_eq : s=C'+β') : s-β' < m-β := by linarith

theorem narrow_rank {m j β C D : ℝ} (rank : 0 ≤ j) (base : 1/3 ≤ C) (inc : D ≤ C)
    (bound : m+3*j ≤ β+j ∨ m+3*j ≤ β+1/3 ∨ m ≤ β-3*j+D) :
    m+j ≤ β+C := by rcases bound with h|h|h <;> linarith

theorem fractions :
    min ((1:ℝ)/40-(8/35)/16) (1/15-(8/35)/4) = 1/105 ∧
    (82:ℝ)/35-1/105=7/3 ∧ (39:ℝ)/35-1/315=10/9 ∧
    (31:ℝ)/40-5/8=3/20 ∧
    (1:ℝ)/4+2/5-28/745=365/596 := by norm_num

#print axioms mixed_mass
#print axioms saving
#print axioms central_count
#print axioms central_witness
#print axioms wide_gap
#print axioms middle_gap
#print axioms narrow_prefix
#print axioms narrow_rank
#print axioms fractions
end ArcIncidence
