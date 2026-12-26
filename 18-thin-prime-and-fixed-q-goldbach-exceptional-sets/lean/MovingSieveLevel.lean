import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MovingSieveLevel

/-- A large prime slot is expanded until one factor is short enough. -/
theorem short_slot {a b c d : ℝ}
    (h : a + b + c + d ≤ 1) (hc : 0 ≤ c) (hd : 334/1000 < d)
    (ha : 25/1000 < a) (hb : 25/1000 < b) :
    (24/1000 < a ∧ a ≤ 334/1000) ∨ (24/1000 < b ∧ b ≤ 334/1000) := by
  by_cases m : a ≤ 334/1000
  · exact Or.inl ⟨by linarith, m⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Two small multipliers and a complete Kloosterman bound. -/
theorem rectangle {x y q : ℝ} (hx : x ≤ 2*25/1000) (hy : y ≤ 2*25/1000)
    (hq : q ≤ 598/1000) : x+y+q/2+q ≤ 997/1000 := by
  linarith

/-- Two affine arguments of the lower sieve at the first breakpoint. -/
theorem initial (y : ℝ) :
    let w := 128/25-128*y/115
    (w-3+y)/2 = 53/50 - 13*y/230 ∧
      243*w/256-19/5+y = 53/50 - 13*y/230 := by
  dsimp
  constructor <;> ring

theorem middle (y : ℝ) :
    ((128/25:ℝ)-3+2*y)/2 = 53/50+y ∧
    243*(128/25)/256-19/5+y = 53/50+y := by
  constructor <;> ring

theorem allocation {s t : ℝ} (hu : s ≤ 2191/10000)
    (ha : t ≤ (4999/5000+s)/2) (hb : t ≤ 243*(4999/5000)/256-9*s/5) :
    t+12/1000000 < 5979/10000 ∧ 2*t-s+24/1000000 < 99983/100000 ∧
    t+2*s+12/1000000 < 993/1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem final_credit {cost sigma credit loss : ℝ}
    (hc : cost ≤ 133919/1000000) (hs : 0 ≤ sigma)
    (ht : 33658/1000000 ≤ sigma) (hx : 58806/100000 ≤ credit)
    (hl : loss ≤ 2/1000000) :
    18/10000 < 1 - 884/1000 - cost + sigma*credit -
      41/1000000 - loss - 2024/100000000 := by
  linarith only [hc, ht, hl, mul_le_mul_of_nonneg_left hx hs]

end MovingSieveLevel

#print axioms MovingSieveLevel.short_slot
#print axioms MovingSieveLevel.rectangle
#print axioms MovingSieveLevel.initial
#print axioms MovingSieveLevel.middle
#print axioms MovingSieveLevel.allocation
#print axioms MovingSieveLevel.final_credit
