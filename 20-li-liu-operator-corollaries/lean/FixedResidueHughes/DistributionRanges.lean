import FixedResidueHughes.ShearBudget
import FixedResidueHughes.LongerDispersion

namespace FixedResidueHughes

theorem shortJunction (Δ η b : ℚ) (hd : (Δ ≤ 31/1000 ∧ η ≤ 24/1000) ∨
    (Δ ≤ 30/1000 ∧ η ≤ 26/1000) ∨ (Δ ≤ 28/1000 ∧ η ≤ 32/1000))
    (hl : 0 ≤ η) (hv : 0 < b) (hb : b ≤ 21/1000000) :
    let r := Δ+η+b
    let H := 2*Δ+b
    Δ-η < r ∧ H < 2*r ∧ 2*H+2*r < (1/2-η-b)/2 := by
  dsimp only
  rcases hd with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 1400000 in
theorem middleJunction (Δ η b a c : ℚ)
    (hd : 28/1000 ≤ Δ) (hu : Δ ≤ 31/1000)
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

theorem rationalSuprema (Δ h ν : ℚ)
    (hp : 364*Δ+61*h < 31/2) (hq : 256*Δ+44*h < 11) :
    (150*ν+96*Δ ≤ 25 → 1/6-2*ν/3 ≤ h → Δ < 2725/87756) ∧
    (1/10 ≤ h → Δ < 33/1280) := by
  refine ⟨fun _ _ => ?_,fun _ => ?_⟩ <;> linarith

theorem extremeShear :
    let r := (2725:ℚ)/87756
    let h := 1/18+96*r/225
    let g := (33:ℚ)/1280
    364*r+61*h=31/2 ∧ 256*r+44*h < 11 ∧
    364*g+61/10 < 31/2 ∧ 256*g+44/10=11 ∧
    (10375:ℚ)/342672 < 31/1000 ∧ (21:ℚ)/835 < 2575/100000 ∧
    r < 35/1000 ∧ g < 26/1000 := by norm_num

theorem balancedFive (h : ℚ) (hh : h < 1/10) (j : ℕ) :
    (j:ℚ)/5 < 1/2-h ∨ 1/2+h < (j:ℚ)/5 := by
  rcases le_or_gt j 2 with hj|hj
  · have hu : (j:ℚ) ≤ 2 := by exact_mod_cast hj
    left
    linarith
  have hl : (3:ℚ) ≤ j := by exact_mod_cast hj
  right
  linarith

theorem shortFailure (d l n : ℚ) (hd : d < n) (hl : l=3*n-d) :
    4*n < 2*l := by linarith

end FixedResidueHughes
