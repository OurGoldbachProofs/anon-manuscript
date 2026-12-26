import FixedResidueHughes.ShearBudget
import FixedResidueHughes.LongerDispersion

namespace FixedResidueHughes

theorem shortPlaneStrip (Δ η b : ℚ) (hd : (Δ ≤ 315/10000 ∧ η ≤ 24/1000) ∨
    (Δ ≤ 30/1000 ∧ η ≤ 26/1000) ∨ (Δ ≤ 28/1000 ∧ η ≤ 32/1000))
    (hl : 0 ≤ η) (hv : 0 < b) (hb : b ≤ 21/1000000) :
    let r := Δ+η+b
    let H := 2*Δ+b
    Δ-η < r ∧ H < 2*r ∧ 2*H+2*r < (1/2-η-b)/2 := by
  dsimp only
  rcases hd with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 1400000 in
theorem middlePlaneStrip (Δ η b a c : ℚ)
    (hd : 28/1000 ≤ Δ) (hu : Δ ≤ 315/10000)
    (he : 24/1000 ≤ η) (hv : η ≤ 32/1000)
    (hb : 0 < b) (hb' : b ≤ 21/1000000)
    (ha : 80/1000 ≤ a) (ha' : a ≤ 801/10000)
    (hc : 50/1000 ≤ c) (hc' : c ≤ 501/10000) :
    let r := Δ+η+b
    let d := 1/2-η-b
    let H := 2*Δ+b
    let T := 2*r-b
    let C := d-a-c
    let s := max (2/1000) (6*Δ+5*η/2-1/4+2/10000)
    H < 2*r ∧ H+r < d/2 ∧ 2*(H+r-b)-d/2 < s ∧
    2*s < T-a ∧ 4*s < T-c ∧ 8*s < C ∧ T < C ∧
    4*s+C/2 < 2*T ∧ 4*s+C/2 < T+2*r ∧ 2*s < a ∧
    max 0 (Δ-η) < r ∧ 2*max 0 (Δ-η)+2*r < d/2 := by
  dsimp only
  rcases le_total (6*Δ+5*η/2-1/4+2/10000) (2/1000:ℚ) with h|h
  · rw [max_eq_left h]
    rcases le_total 0 (Δ-η) with h'|h'
    · rw [max_eq_right h']
      (repeat' apply And.intro) <;> linarith
    · rw [max_eq_left h']
      (repeat' apply And.intro) <;> linarith
  · rw [max_eq_right h]
    rcases le_total 0 (Δ-η) with h'|h'
    · rw [max_eq_right h']
      (repeat' apply And.intro) <;> linarith
    · rw [max_eq_left h']
      (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
