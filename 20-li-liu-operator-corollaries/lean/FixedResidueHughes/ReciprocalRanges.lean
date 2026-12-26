import FixedResidueHughes.RepeatedCompletion

namespace FixedResidueHughes

def repeatedConditions (R T s A B : ℚ) : Prop :=
  let V := R-T
  let w := s+R/2-T
  s < R/2 ∧ (0 ≤ w → w < 1/50 ∧ 4/100 < A ∧
    A+2*w < V ∧ B+4*w < V ∧ 8*w < R-A-B ∧ 8*w+R-A-B < 2*V)

set_option maxHeartbeats 1800000 in
theorem twiceThenTwice (ρ z g f a b A B : ℚ)
    (hr : 195602/1000000 ≤ ρ) (hr' : ρ ≤ 195604/1000000)
    (hz : 0 ≤ z) (hg : 0 ≤ g) (hf : 3*z ≤ f)
    (ha : 255460/1000000 ≤ a) (ha' : a ≤ 255464/1000000)
    (hb : 217540/1000000 ≤ b) (hb' : b ≤ 217544/1000000)
    (hA : 1415/10000 ≤ A) (hA' : A ≤ 14151/100000)
    (hB : 1095/10000 ≤ B) (hB' : B ≤ 10951/100000) :
    let δ := (489:ℚ)/10000
    let s := (18959:ℚ)/1000000
    let t := s-f/3-g
    let T := 2*ρ-2*δ+f-z-2*g
    let R := 1/2+δ+2*ρ-z-2*g-a-b
    4*δ < ρ ∧ 3*δ/2+ρ-1/4 < s ∧
      (0 ≤ t → z+2*g+2*s < a ∧ 2*t+a < T ∧ 4*t+b < T ∧
        repeatedConditions R T (4*t) A B) := by
  dsimp only [repeatedConditions]
  refine ⟨by linarith,by linarith,fun _ => ⟨by linarith,by linarith,by linarith,by linarith,?_⟩⟩
  intro hw
  (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 2400000 in
theorem fourThenTwice (ρ z g f a b c d A B : ℚ)
    (hr : 138362/1000000 ≤ ρ) (hr' : ρ ≤ 138364/1000000)
    (hz : 0 ≤ z) (hg : 0 ≤ g) (hf : 3*z ≤ f)
    (ha : 152010/1000000 ≤ a) (ha' : a ≤ 152014/1000000)
    (hb : 146500/1000000 ≤ b) (hb' : b ≤ 146504/1000000)
    (hc : 135480/1000000 ≤ c) (hc' : c ≤ 135484/1000000)
    (hd : 113450/1000000 ≤ d) (hd' : d ≤ 113454/1000000)
    (hA : 692/10000 ≤ A) (hA' : A ≤ 6921/100000)
    (hB : 573/10000 ≤ B) (hB' : B ≤ 5731/100000) :
    let δ := (959:ℚ)/100000
    let s := (2754:ℚ)/1000000
    let t := s-f/3-g
    let T := 2*ρ-2*δ-1/10+f-z-2*g
    let R := 1/2+δ+2*ρ-z-2*g-a-b-c-d
    4*δ+1/10 < ρ ∧ 3*δ/2+1/10+ρ-1/4 < s ∧
      (0 ≤ t → z+2*g+2*s < a ∧ 2*t+a < T ∧ 4*t+b < T ∧
        8*t+c < T ∧ 16*t+d < T ∧ repeatedConditions R T (16*t) A B) := by
  dsimp only [repeatedConditions]
  refine ⟨by linarith,by linarith,fun _ =>
    ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩⟩
  intro hw
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
