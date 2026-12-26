import FixedResidueHughes.PairedPositions

namespace FixedResidueHughes

def liftDelta : ℚ := 1018/100000

def fourPositions (δ η r s a b c : ℚ) : Prop :=
  let d := 1/2+δ-2*r
  let C := d-a-b-c
  let T := 2*r+δ+η
  0 < s ∧ 9*r+15*δ/2-1/4 < s ∧ 2*s < a ∧ T+2*s < 4*r ∧
    2*s < 2*T-a ∧ 4*s < 2*T-b ∧ 8*s < 4*T-c ∧
    4*r < C ∧ 8*s < C/2 ∧ 8*s+C/2 < 2*T+2*(δ+η)

theorem cycleRoom (δ η r : ℚ) (h : δ+η < r) (h' : 3*δ < 2*r)
    (he : 0 ≤ η) (hd : 0 < δ) (hm : 16*r+3*δ < 1/2-η) :
    let z := max 0 (δ-η)
    let b := 2*r-δ-η
    3*z < 2*r ∧ 2*z < b ∧ r < b ∧ 16*r+3*z < 1/2-η ∧
    4*r+δ-η < (1/2+δ-2*r)/2 ∧ 2*z+2*r < (1/2+δ-2*r)/2 := by
  dsimp only
  rcases le_total 0 (δ-η) with hz|hz
  · rw [max_eq_right hz]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left hz]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem initialCycle (η r : ℚ) (hu : η ≤ 9/1000)
    (hl : 192/10000 ≤ r) (hr : r ≤ 1921/100000) :
    liftDelta+η < r ∧ 3*liftDelta < 2*r ∧ 16*r+3*liftDelta < 1/2-η ∧
    9*r+15*liftDelta/2 < 1/4 := by
  unfold liftDelta
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 800000 in
theorem junctionInterval (η r a b c : ℚ) (he : 9/1000 ≤ η) (hu : η ≤ 1019/100000)
    (hl : liftDelta+η+2/1000000 ≤ r) (hr : r ≤ liftDelta+η+4/1000000)
    (ha : 101/1000 ≤ a) (ha' : a ≤ 10101/100000)
    (hb : 81/1000 ≤ b) (hb' : b ≤ 8101/100000)
    (hc : 125/1000 ≤ c) (hc' : c ≤ 12501/100000) :
    liftDelta+η < r ∧ 3*liftDelta < 2*r ∧ 16*r+3*liftDelta < 1/2-η ∧
    fourPositions liftDelta η r (max (3/10000) (9*r+15*liftDelta/2-1/4+3/100000)) a b c := by
  unfold liftDelta at *
  dsimp only [fourPositions]
  rcases le_total (9*r+15*(1018/100000)/2-1/4+3/100000) (3/10000:ℚ) with h|h
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem nextCycle (r a b c : ℚ)
    (hl : 18212/1000000 ≤ r) (hr : r ≤ 18214/1000000)
    (ha : 86/1000 ≤ a) (ha' : a ≤ 8601/100000)
    (hb : 76/1000 ≤ b) (hb' : b ≤ 7601/100000)
    (hc : 153/1000 ≤ c) (hc' : c ≤ 15301/100000) :
    let δ := (1214:ℚ)/100000
    127/10664 < δ ∧ δ < r ∧ 3*δ < 2*r ∧ 16*r+3*δ < 1/2 ∧
    fourPositions δ 0 r (5/1000) a b c := by
  dsimp only [fourPositions]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem sideInterval (η r : ℚ) (hl : 1019/100000 ≤ η) (hu : η ≤ 31/1000)
    (hr : 42/1000 ≤ r) (ht : r ≤ 421/10000) :
    liftDelta < η ∧ η+liftDelta < r ∧ 5*r+7*liftDelta/2 < 1/4 ∧
    4*r+liftDelta-η < (1/2+liftDelta-2*r)/2 := by
  unfold liftDelta
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 800000 in
theorem outerInterval (η r a b : ℚ)
    (he : 31/1000 ≤ η) (hh : η ≤ 3961/100000)
    (hr : η+liftDelta+2/1000000 ≤ r) (hr' : r ≤ η+liftDelta+4/1000000)
    (ha : 799/10000 ≤ a) (ha' : a ≤ 7991/100000)
    (hb : 106/10000 ≤ b) (hb' : b ≤ 1061/100000) :
    let δ := liftDelta
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := max (5*r+7*δ/2-1/4+2/100000) (1/1000)
    δ < η ∧ δ+η < r ∧ 4*r+δ-η < d/2 ∧ 4*(r+δ)-d/2 < s ∧
    2*s < a ∧ 2*s < T-a ∧ 4*s < T-b ∧ 0 < s ∧ residualTest (d-a-b) T r s 4 := by
  unfold liftDelta at *
  dsimp only [residualTest]
  rcases le_total (5*r+7*(1018/100000)/2-1/4+2/100000) (1/1000:ℚ) with h|h
  · rw [max_eq_right h]
    (repeat' apply And.intro) <;> linarith
  · rw [max_eq_left h]
    (repeat' apply And.intro) <;> linarith

theorem singleLift (r a b c : ℚ)
    (hr : 39167/1000000 ≤ r) (hu : r ≤ 39169/1000000)
    (ha : 8/100 ≤ a) (ha' : a ≤ 8001/100000)
    (hb : 5/100 ≤ b) (hb' : b ≤ 5001/100000)
    (hc : 76/1000 ≤ c) (hc' : c ≤ 7601/100000) :
    let δ := (1958:ℚ)/100000
    let η := (19585:ℚ)/1000000
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := (144:ℚ)/10000
    7/360 < δ ∧ δ < η ∧ η+δ < r ∧ 4*r+δ-η < d/2 ∧ 4*(r+δ)-d/2 < s ∧
    2*s < a ∧ 2*s < T-a ∧ 4*s < T-b ∧ 8*s < 2*T-c ∧
    T+2*s < 4*r ∧ residualTest (d-a-b-c) T r s 8 := by
  dsimp only [residualTest]
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
