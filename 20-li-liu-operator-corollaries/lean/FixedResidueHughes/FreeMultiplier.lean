import FixedResidueHughes.CurveSteps

namespace FixedResidueHughes

/-- Over the common primes the ratio v satisfies v³ = A'/A.
The transformed coefficient is determined by the cube of a difference. -/
theorem transformedParameter {K : Type} [Field K] (A v B : K)
    (h : A*v^3 = B) (ha : B ≠ 0) :
    A*(1-v)^3 = B*(v⁻¹-1)^3 := by
  have hv : v ≠ 0 := by
    intro e
    rw [e] at h
    simp at h
    exact ha h.symm
  rw [← h, mul_assoc, ← mul_pow]
  congr 2
  rw [mul_sub, mul_inv_cancel₀ hv, mul_one]

theorem distinctSquareSlopes {K : Type} [Field K] (v x y A B : K)
    (h : x^2*v^3 = A) (k : y^2*v^3 = B) (hn : A ≠ B) :
    x-y ≠ 0 ∧ x+y ≠ 0 := by
  constructor
  · intro e
    exact hn (by rw [← h, ← k, sub_eq_zero.mp e])
  · intro e
    have he : x^2 = y^2 := by linear_combination (x-y)*e
    exact hn (by rw [← h, ← k, he])

theorem combinedSquareSlopes {K : Type} [Field K] (v x y A B : K)
    (h : x^2*v^3 = A) (k : y^2*v^3 = B) :
    ((x-y)^2*v^3-A-B)^2 = 4*A*B := by
  rw [← h, ← k]
  ring

/-- The diagonal still has one free multiplier in its progression. -/
theorem multiplierCount (u a s d : ℚ) (hs : a+2*s < u) (hd : d ≤ a) :
    2*s < u-a ∧ d+2*s < u := by constructor <;> linarith

set_option maxHeartbeats 1800000 in
theorem freeMultiplierSchedule (ρ f z γ a b c : ℚ)
    (hr : 141601 ≤ ρ) (hr' : ρ ≤ 141602)
    (hz : 0 ≤ z) (hf : 3*z ≤ f) (hg : 0 ≤ γ) (h : f/3+γ ≤ 7210)
    (ha : 70000 ≤ a) (ha' : a ≤ 70002)
    (hb : 133100 ≤ b) (hb' : b ≤ 133102)
    (hc : 104400 ≤ c) (hc' : c ≤ 104402) :
    let s := 7210-f/3-γ
    let t := 2*ρ-120800+f-z-2*γ
    let M := 510400-z-a
    let V := M-b-c
    4*10400+100000 < ρ ∧ 3*10400/2+100000+ρ-250000 < (7210:ℚ) ∧
    z+2*γ+2*7210 < a ∧ a+2*s < 100000 ∧
    b+4*s < t ∧ c+8*s < t ∧ 16*s < V ∧ 8*s+V/2 < t := by
  dsimp only
  (repeat' apply And.intro) <;> linarith

theorem freeMultiplierShort (z f w : ℚ) (hz : 0 ≤ z) (hf : 3*z ≤ f)
    (hw : 3*w ≤ f) :
    let t := 120800-f+w
    2*t < 510400/2-z ∧ (110000 ≤ z → t < 0) ∧
    7210-f+2*w ≤ 7210-f/3 := by
  dsimp only
  refine ⟨?_,fun _ => ?_,?_⟩ <;> linarith

end FixedResidueHughes
