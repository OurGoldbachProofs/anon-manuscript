import FixedResidueHughes.SquarePowers

namespace FixedResidueHughes

def fullCost (k r δ : ℚ) := 4*k*(r+δ)
def cycleSlope (k : ℚ) := k-1/2
def endDen (k t c : ℚ) := 2*((4*k*t+2)*c+4*k*t-1)

theorem allPositions (k r δ η : ℚ) :
    let b := differencePower δ r η
    let h := freqPower δ r η
    2*k*(h+2*r-b)=fullCost k r δ ∧
      2*k*(h+2*r)-(2*k-1)*b=fullCost k r δ+b := by
  dsimp [fullCost,differencePower,freqPower]
  constructor <;> ring

theorem regularCap (r δ η k : ℚ) (hr : δ+η < r)
    (he : 0 ≤ η) (hd : 0 ≤ δ) (hk : 2 ≤ k) (hc : (2*k-1)*δ < 2*r) :
    let z := max 0 (δ-η)
    let b := differencePower δ r η
    (2*k-1)*z < 2*r ∧ (2*k-2)*z < b ∧ z < r ∧ r < b ∧ b ≤ 2*r := by
  dsimp [differencePower]
  have h := mul_nonneg (sub_nonneg.mpr hk) he
  rcases le_total δ η with ht|ht
  · rw [max_eq_left (by linarith : δ-η ≤ 0)]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_right (by linarith : 0 ≤ δ-η)]
    have h' := mul_nonneg (sub_nonneg.mpr hk) hd
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem necessaryPrice (k t c r δ : ℚ) (hp : 0 < 4*k*t+2)
    (hd : c*δ < r) (hc : t*fullCost k r δ < basePower δ r) :
    endDen k t c * δ < 1 := by
  have h := mul_lt_mul_of_pos_left hd hp
  unfold endDen
  unfold fullCost basePower at hc
  linarith

theorem chooseRadius (k t c δ : ℚ) (h : 0 < c) (hd : 0 < endDen k t c)
    (hg : δ < 1/endDen k t c) (hp : 1 < 4*k*t) :
    let r := c/endDen k t c
    c*δ < r ∧ t*fullCost k r δ < basePower δ r := by
  dsimp only
  constructor
  · simpa only [← mul_div_assoc, mul_one] using mul_lt_mul_of_pos_left hg h
  have he : (4*k*t+2)*(c/endDen k t c)+(4*k*t-1)*(1/endDen k t c)=1/2 := by
    field_simp
    unfold endDen
    ring
  have := mul_lt_mul_of_pos_left hg (sub_pos.mpr hp)
  unfold fullCost basePower
  linarith

theorem twoMomentRange (r δ : ℚ) (hd : 0 ≤ δ) (hc : 2*δ < r)
    (ht : r ≤ 1/27) :
    δ < r/2 ∧ δ+r/2 < r ∧ 2*(fullCost 1 r δ+(r/2-δ)) < basePower δ r ∧
      basePower δ r < 1/2 := by
  unfold fullCost basePower
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem binaryTwoMoment (r δ : ℚ) (hd : 0 ≤ δ) (hc : 2*δ < r)
    (ht : r ≤ 1/39) :
    δ < r/2 ∧ δ+r/2 < r ∧ 3*(fullCost 1 r δ+(r/2-δ)) < basePower δ r ∧
      basePower δ r < 1/2 := by
  unfold fullCost basePower
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem realCostTransfer (k r δ η : ℚ) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hr : δ+η < r) (hk : 2 ≤ k) :
    let z := max 0 (δ-η)
    let b := differencePower δ r η
    let h := 2*r+z
    2*k*(h+2*r-b) ≤ fullCost k r δ + 2*k*η ∧
    2*(h+2*r-b) < fullCost k r δ ∧ 2*(δ+2*r) ≤ fullCost k r δ := by
  dsimp [differencePower,fullCost]
  have hp : 0 < r := by linarith
  have hr' := mul_nonneg (sub_nonneg.mpr hk) hp.le
  have hd' := mul_nonneg (sub_nonneg.mpr hk) hd
  have hh := mul_nonneg (show 0 ≤ k by linarith) he
  rcases le_total δ η with h|h
  · rw [max_eq_left (by linarith : δ-η ≤ 0)]
    refine ⟨?_,?_,?_⟩ <;> linarith
  · rw [max_eq_right (by linarith : 0 ≤ δ-η)]
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem completionRemainder (k r δ η : ℚ) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hr : δ+η < r) (hk : 2 ≤ k) (hc : 2*fullCost k r δ < basePower δ r) :
    4*k*r+(2*k-1)*δ < 1/2-η := by
  unfold fullCost basePower at hc
  have := mul_nonneg (sub_nonneg.mpr hk) hd
  have := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ r by linarith)
  linarith

theorem shortWidth (k r δ η : ℚ) (he : 0 ≤ r) (hk : 1 ≤ k) (hd : 0 ≤ δ)
    (hc : 2*fullCost k r δ < basePower δ r) (h : η+δ < r) :
    10*η+17*δ < 1/2 := by
  have := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ r+δ by linarith)
  unfold fullCost basePower at hc
  linarith

theorem traceTable :
    endDen 1 2 2 = 54 ∧ endDen 1 3 2 = 78 ∧
    endDen 2 2 (cycleSlope 2) = 84 ∧ endDen 2 3 (cycleSlope 2) = 124 ∧
    endDen 3 2 (cycleSlope 3) = 176 ∧ endDen 3 3 (cycleSlope 3) = 260 ∧
    endDen 4 2 (cycleSlope 4) = 300 ∧ endDen 4 3 (cycleSlope 4) = 444 ∧
    (1/4+1/108 : ℚ) = 7/27 ∧ (1/4+1/168 : ℚ) = 43/168 := by
  norm_num [endDen,cycleSlope]

theorem higherLoss (k t : ℚ) (hk : 2 ≤ k) (ht : 2 ≤ t) :
    endDen k t (cycleSlope k) < endDen (k+1) t (cycleSlope (k+1)) := by
  unfold endDen cycleSlope
  have h := mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ t by linarith)
  linarith

theorem evenPerfectDiagonal (k r δ : ℚ) (hd : δ < r) (h : 3 ≤ k)
    (hp : 0 ≤ δ) (ht : 2*fullCost k r δ < basePower δ r) :
    δ < 1/50 := by
  have := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r+δ by linarith)
  unfold fullCost basePower at ht
  linarith

theorem splitOutside (r δ η s : ℚ) (h : freqPower δ r η < 2*s)
    (hc : δ+η < r) (he : δ < η)
    (ho : 2*(2*(freqPower δ r η + r+s - differencePower δ r η)) <
      basePower δ r) : δ < 1/54 := by
  unfold freqPower differencePower basePower at *
  linarith

end FixedResidueHughes
