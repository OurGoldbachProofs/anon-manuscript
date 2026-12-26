import FixedResidueHughes.DualCongruences

namespace FixedResidueHughes

def stepDelta : ℚ := 21/2000

theorem centreStrip (η r : ℚ) (hu : η ≤ 8/1000)
    (hr : 1851/100000 ≤ r) (hr' : r ≤ 1852/100000) :
    stepDelta+η < r ∧ 3*stepDelta < 2*r ∧ 16*r+3*stepDelta < 1/2-η ∧
      9*r+15*stepDelta/2 < 1/4 := by
  unfold stepDelta
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
theorem fourEdgeStrip (η r a b : ℚ)
    (hl : 8/1000 ≤ η) (hu : η ≤ 1051/100000)
    (hr : stepDelta+η+2/1000000 ≤ r) (hr' : r ≤ stepDelta+η+4/1000000)
    (ha : 86/1000 ≤ a) (ha' : a ≤ 8601/100000)
    (hb : 45/1000 ≤ b) (hb' : b ≤ 4501/100000) :
    let δ := stepDelta
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let C := d-a-b
    let s := max (1/1000) (9*r+15*δ/2-1/4+5/100000)
    δ+η < r ∧ 3*δ < 2*r ∧ 16*r+3*δ < 1/2-η ∧
      0 < s ∧ 9*r+15*δ/2-1/4 < s ∧ 2*s < a ∧
      2*s+a < 2*T ∧ 4*s+b < 2*T ∧ T+12*r < C ∧
      4*s+C/2 < 4*T ∧ 2*s < T := by
  unfold stepDelta at *
  dsimp only
  rcases le_total (9*r+15*(21/2000)/2-1/4+5/100000) (1/1000:ℚ) with e|e
  · rw [max_eq_left e]
    (repeat' apply And.intro) <;> linarith
  · rw [max_eq_right e]
    (repeat' apply And.intro) <;> linarith

theorem simpleStrip (η r : ℚ) (he : 1051/100000 ≤ η) (hh : η ≤ 31/1000)
    (hl : 42/1000 ≤ r) (hr : r ≤ 421/10000) :
    stepDelta < η ∧ stepDelta+η < r ∧ 5*r+7*stepDelta/2 < 1/4 ∧
    4*r+stepDelta-η < (1/2+stepDelta-2*r)/2 := by
  unfold stepDelta
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
theorem longStrip (η r a b : ℚ) (he : 31/1000 ≤ η) (hh : η ≤ 3892/100000)
    (hr : η+stepDelta+2/1000000 ≤ r) (hu : r ≤ η+stepDelta+4/1000000)
    (ha : 80/1000 ≤ a) (ha' : a ≤ 8001/100000)
    (hb : 12/1000 ≤ b) (hb' : b ≤ 1201/100000) :
    let δ := stepDelta
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := max (5*r+7*δ/2-1/4+3/100000) (1/1000)
    δ < η ∧ δ+η < r ∧ 4*r+δ-η < d/2 ∧ 4*(r+δ)-d/2 < s ∧
    2*s < a ∧ 2*s < T-a ∧ 4*s < T-b ∧ 0 < s ∧ residualTest (d-a-b) T r s 4 := by
  unfold stepDelta at *
  dsimp only [residualTest]
  rcases le_total (5*r+7*(21/2000)/2-1/4+3/100000) (1/1000:ℚ) with h|h
  · rw [max_eq_right h]
    (repeat' apply And.intro) <;> linarith
  · rw [max_eq_left h]
    (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
