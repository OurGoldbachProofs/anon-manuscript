import Init
namespace GraphMatroidFrontier

-- Arithmetic interface to the independent integer sums. The sums are external.
def ExactPower (p e t : Nat) : Prop := p^e ∣ t ∧ ¬ p^(e+1) ∣ t

theorem heisenbergDigit {t : Nat} (h : t = 1477670782269469248) :
    ExactPower 3 9 t := by
  rw [h,ExactPower]
  decide +kernel

theorem modularDigit {t : Nat} (h : t = 1477532807935799904) :
    ExactPower 3 9 t := by
  rw [h,ExactPower]
  decide +kernel

theorem rankTwoDigit {t : Nat} (h : t = 4431730326458552091) :
    ExactPower 3 10 t := by
  rw [h,ExactPower]
  decide +kernel

theorem frobeniusDigit {t : Nat} (h : t = 826814671200) :
    ExactPower 3 3 t ∧ ExactPower 7 3 t := by
  rw [h]
  unfold ExactPower
  decide +kernel

theorem eightDigit : ExactPower 2 7 384 := by
  unfold ExactPower
  decide +kernel

end GraphMatroidFrontier
