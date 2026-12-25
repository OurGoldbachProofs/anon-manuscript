import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LegendreSqueeze

/-- Upper bounds at the endpoint a = 10/11. -/
structure CellPrice (t p b f tail : ℝ) : Prop where
  threeSmall : t ≤ 676539/1000000
  markedPair : p ≤ 126271/1000000
  four : b ≤ 157088/1000000
  five : f ≤ 28415/1000000
  higher : tail ≤ 1839/1000000

theorem beforeShaving {t p b f tail : ℝ} (h : CellPrice t p b f tail) :
    984/100000 < 1-t-p-b-f-tail := by
  rcases h with ⟨_,_,_,_,_⟩
  linarith

theorem afterShaving {t p b f tail : ℝ} (h : CellPrice t p b f tail) (top : ℝ)
    (hd : top ≤ 976/100000) :
    8/100000 < 1-t-p-b-f-tail-top := by linarith [beforeShaving h]

theorem macroscopic (loss rate : ℝ) (h : loss ≤ 788/1000) (ht : rate ≤ 179) :
    33/1000 ≤ 1-loss-rate/1000 := by linarith

theorem narrow (loss price : ℝ) (h : loss ≤ 899/1000) (ht : price ≤ 857) :
    15/1000 ≤ 1-loss-price/10000 := by linarith

theorem simultaneous (loss price : ℝ) (h : loss ≤ 947/1000) (ht : price ≤ 913) :
    7/1000 ≤ 1-loss-price/20000 := by linarith

theorem largerCut (loss rate : ℝ) (h : loss ≤ 661/1000) (ht : rate ≤ 152) :
    35/1000 ≤ 1-loss-rate/500 := by linarith

theorem hyperbolaBudget :
    (2:ℚ)/3 + (2/3)*(2*249/1000) = 749/750 ∧
    (1:ℚ)/2 + 3/1000 + (3/4)*(2*249/1000) < 749/750 ∧
    (2:ℚ)*249/1000 + 2/500 < 749/750 := by norm_num

/-- Truncating the two-dimensional Selberg normalizing sum
    by charging every excluded large prime. -/
theorem sieveDenominator (g all removed u r : ℝ)
    (total : all = r^2/2) (cover : all - removed ≤ g)
    (debit : removed ≤ r^2*u) :
    r^2*(1-2*u)/2 ≤ g := by linarith

theorem applyPrice (prime total longTotal w shortG longG topG longTop errS errL
    loss charge : ℝ) (hw : 0 ≤ w)
    (minor : total-shortG-topG ≤ prime)
    (rounding : w*longTotal-errS ≤ total)
    (mass : 1-loss-errL ≤ longTotal-longG-longTop)
    (debit : topG-w*longTop ≤ w*charge) :
    w*(1-loss-charge) - (shortG-w*longG) - errS - w*errL ≤ prime := by
  linarith only [minor,rounding,mul_le_mul_of_nonneg_left mass hw,debit]

theorem bracket :
    (113:ℚ)/125 < 85/94 ∧ (85:ℚ)/94 < 68/75 ∧ (68:ℚ)/75 < 10/11 ∧
    (457:ℚ)/500 - 10/11 = 27/5500 := by norm_num

end LegendreSqueeze
#print axioms LegendreSqueeze.beforeShaving
#print axioms LegendreSqueeze.afterShaving
#print axioms LegendreSqueeze.macroscopic
#print axioms LegendreSqueeze.narrow
#print axioms LegendreSqueeze.simultaneous
#print axioms LegendreSqueeze.largerCut
#print axioms LegendreSqueeze.hyperbolaBudget
#print axioms LegendreSqueeze.sieveDenominator
#print axioms LegendreSqueeze.applyPrice
#print axioms LegendreSqueeze.bracket
