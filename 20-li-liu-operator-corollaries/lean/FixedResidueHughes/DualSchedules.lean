import FixedResidueHughes.JointCritical
import FixedResidueHughes.ReturnLattice

namespace FixedResidueHughes

/-- All input lengths in this file are in millionths of the exponent. -/
def jointRegion (r a b u : ℚ) : Prop :=
  let δ := (12800 : ℚ)
  let s := (18850 : ℚ)
  let M := 500000+δ-2*r
  let V := M-a-b-u
  let T := 2*r+δ
  3*δ < 2*r ∧ 16*r+3*δ < 500000 ∧ T+2*r < M/2 ∧
    8*(r+δ)-M/2 < s ∧ 2*s < a ∧ 2*s < T ∧ a+2*s < 2*T ∧ b+4*s < 2*T ∧
    8*r+2*T < V ∧ 8*s+2*u < 8*T ∧ 8*s+u+V/2 < 8*T ∧ 8*s+V < 8*T

set_option maxHeartbeats 1000000 in
theorem jointRegionValid (r a b u : ℚ)
    (hr : 19202 ≤ r) (hr' : r ≤ 19204)
    (ha : 64550 ≤ a) (ha' : a ≤ 64553) (hb : 26800 ≤ b) (hb' : b ≤ 26803)
    (hu : 126000 ≤ u) (hu' : u ≤ 126003) :
    jointRegion r a b u := by
  dsimp only [jointRegion]
  (repeat' apply And.intro) <;> linarith

def twoPass (δ η r a b u s : ℚ) : Prop :=
  let M := 500000+δ-2*r
  let C := M-a-b
  let V := C-u
  let T := 2*r+δ+η
  let H := 2*r+δ-η
  let w := 4*s+C/2-2*T
  δ < η ∧ δ+η < r ∧ H+2*r < M/2 ∧ 4*(r+δ)-M/2 < s ∧ 0 < s ∧
    2*s < a ∧ 3*s < 2*H ∧ a+2*s < T ∧ b+4*s < T ∧
    4*r+2*s < C ∧ 2*T < C ∧ 4*r < V ∧ 2*H < V ∧
    u+2*w < 2*H ∧ V/2+2*w < 2*H

set_option maxHeartbeats 1800000 in
theorem asymmetricLift (r a b u : ℚ)
    (hr : 40604 ≤ r) (hr' : r ≤ 40606)
    (ha : 73600 ≤ a) (ha' : a ≤ 73603) (hb : 25420 ≤ b) (hb' : b ≤ 25423)
    (hu : 113350 ≤ u) (hu' : u ≤ 113353) :
    twoPass 20300 20302 r a b u (5*r+7*20300/2-250000+6) := by
  dsimp only [twoPass]
  (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 4500000 in
theorem outerTwoPass (δ η r a b u : ℚ) (he : 31000 ≤ η)
    (hp : (δ=10800 ∧ η ≤ 39001 ∧ 2000 ≤ b ∧ b ≤ 2003) ∨
           (δ=10502 ∧ η ≤ 39601 ∧ 1100 ≤ b ∧ b ≤ 1103))
    (hr : δ+η+2 ≤ r) (hr' : r ≤ δ+η+4)
    (ha : 75710 ≤ a) (ha' : a ≤ 75713)
    (hu : 111170 ≤ u) (hu' : u ≤ 111173) :
    twoPass δ η r a b u (max 100 (5*r+7*δ/2-250000+6)) := by
  dsimp only [twoPass]
  rcases le_total 100 (5*r+7*δ/2-250000+6) with i|i
  · rw [max_eq_right i]
    rcases hp with ⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩ <;>
      (repeat' apply And.intro) <;> linarith
  · rw [max_eq_left i]
    rcases hp with ⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩ <;>
      (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 3200000 in
theorem innerFourPass (δ η r a b u : ℚ)
    (hd : 9850 ≤ δ) (hd' : δ ≤ 10800) (he : 7700 ≤ η) (he' : η ≤ δ+2)
    (hr : δ+η+2 ≤ r) (hr' : r ≤ δ+η+4)
    (ha : 78680 ≤ a) (ha' : a ≤ 78683) (hb : 27760 ≤ b) (hb' : b ≤ 27763)
    (hu : 120300 ≤ u) (hu' : u ≤ 120303) :
    let s := max 100 (9*r+15*δ/2-250000+6)
    let M := 500000+δ-2*r
    let C := M-a-b
    let V := C-u
    let T := 2*r+δ+η
    let H := 2*r+δ-η
    let w := 4*s+C/2-4*T
    δ+η < r ∧ 3*δ < 2*r ∧ 16*r+3*δ+η < 500000 ∧ H+2*r < M/2 ∧
     8*(r+δ)-M/2 < s ∧ 2*s < a ∧ 3*s < 2*H ∧ a+2*s < 2*T ∧ b+4*s < 2*T ∧
     T+12*r < C ∧ 4*r+3*H < V ∧ 4*r+3*H+(12*r-V)/2 < V ∧
     u+2*w < 4*H ∧ V/2+2*w < 4*H := by
  dsimp only
  rcases le_total 100 (9*r+15*δ/2-250000+6) with i|i
  · rw [max_eq_right i]
    (repeat' apply And.intro) <;> linarith
  · rw [max_eq_left i]
    (repeat' apply And.intro) <;> linarith

theorem twoPlainStrips (δ η r : ℚ) (hd : 9850 ≤ δ) (hu : δ ≤ 10800)
    :
    (η ≤ 7700 → 18510 ≤ r → r ≤ 18512 →
      δ+η < r ∧ 3*δ < 2*r ∧ 16*r+3*δ+η < 500000 ∧ 9*r+15*δ/2 < 250000) ∧
    (δ+2 ≤ η → η ≤ 31000 → 41810 ≤ r → r ≤ 41812 →
      δ+η < r ∧ 5*r+7*δ/2 < 250000 ∧ 5*r+δ/2-η < 250000) := by
  constructor
  · intro _ _ _
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · intro _ _ _ _
    refine ⟨?_,?_,?_⟩ <;> linarith

end FixedResidueHughes
