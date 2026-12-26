import FixedResidueHughes.DualSchedules
import FixedResidueHughes.SieveMesh

namespace FixedResidueHughes

set_option maxHeartbeats 2500000 in
theorem widerTwoPass (η r a b u : ℚ) (he : 31000 ≤ η) (he' : η ≤ 40801)
    (hr : 9850+η+2 ≤ r) (hr' : r ≤ 9850+η+4)
    (ha : 76400 ≤ a) (ha' : a ≤ 76403) (hb : 900 ≤ b) (hb' : b ≤ 903)
    (hu : 110400 ≤ u) (hu' : u ≤ 110403) :
    twoPass 9850 η r a b u (max 100 (5*r+34475-250000+6)) := by
  dsimp only [twoPass]
  rcases le_total 100 (5*r+34475-250000+6) with i|i
  · rw [max_eq_right i]
    (repeat' apply And.intro) <;> linarith
  · rw [max_eq_left i]
    (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 1300000 in
theorem signedBox (q m n a : ℚ)
    (hc : (q = 510800 ∧ m ≤ 461000 ∧ n ≤ 148600 ∧ 170260 ≤ a ∧ a ≤ 170270) ∨
      (q = 510502 ∧ m ≤ 460400 ∧ n ≤ 149100 ∧ 170160 ≤ a ∧ a ≤ 170170) ∨
      (q = 509850 ∧ m ≤ 459200 ∧ n ≤ 150100 ∧ 169950 ≤ a ∧ a ≤ 169960))
    (hf : -10 ≤ m+2*n+5*q/2-2000000) :
    let t := q-1000000+m+n
    let s := 2*t+q/2-m+20
    0 < s ∧ s < t ∧ t < n ∧ 2*t < q ∧ 2*(q-m) < a ∧ t < a ∧
    q-a-t > n ∧ 2*s < 2*t-a ∧ 2*s < 2*t-(q-a)/2 := by
  dsimp only
  rcases hc with ⟨rfl,_,_,_,_⟩|⟨rfl,_,_,_,_⟩|⟨rfl,_,_,_,_⟩ <;>
    (repeat' apply And.intro) <;> linarith

theorem obstructionTriple (a b c L : ℚ) (h : 1 ≤ a+b+c)
    (hc : c < L) (hl : L < 1/2) : L < a+b ∧ 1-L < a+b := by
  constructor <;> linarith

theorem signedLossComparison (main model error retained missing : ℚ)
    (he : model-retained-missing ≤ error)
    (hr : retained ≤ main) :
    model-missing-error ≤ main := by linarith

theorem firstTwoLosses :
    (1:ℚ)/94 < 108/10000 ∧ 21/2000 < (10502:ℚ)/1000000 ∧
    (1:ℚ)-(13650+66064+8795+12+26+1+3347+2922+86)/100000-1/2000 > 1/20 ∧
    (1:ℚ)-(13293+65467+8496+8+26+1+3074+2644+51)/100000-1/2000 > 1/15 := by
  norm_num

theorem thirdLoss (low rev six : ℚ)
    (ha : low ≤ 2800) (hb : rev ≤ 2400) (hc : six ≤ 24) :
    1-(12342+64281+7692+3+20+1+low+rev+six)/100000-1/2000 > 1/10 := by
  linarith

end FixedResidueHughes
