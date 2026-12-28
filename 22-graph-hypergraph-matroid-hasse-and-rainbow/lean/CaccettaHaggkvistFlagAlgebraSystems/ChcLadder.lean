import CaccettaHaggkvistFlagAlgebraSystems.ChcShenThreshold
import CaccettaHaggkvistFlagAlgebraSystems.ChcThreshold
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-- The order of the exact constants, with no decimal approximation for radicals. -/
theorem strict_ladder :
    (68487 : ℝ) / 200000 < 5407 / 15625 ∧
    (5407 : ℝ) / 15625 < 693 / 2000 ∧
    (693 : ℝ) / 2000 < 2207 / 6250 ∧
    (2207 : ℝ) / 6250 < 3 - Real.sqrt 7 ∧
    3 - Real.sqrt 7 < (2 * Real.sqrt 6 - 3) / 5 ∧
    (2 * Real.sqrt 6 - 3) / 5 < (3 - Real.sqrt 5) / 2 := by
  have hs := Shen.coefficient_interval
  have ha : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hl : 2449 / 1000 < Real.sqrt 6 := by
    by_contra! h
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg _) h
    linarith only [ha,hh]
  have hu : Real.sqrt 6 < 2450 / 1000 := by
    nlinarith only [ha,sq_nonneg (Real.sqrt 6 - 2450/1000)]
  have hv : Real.sqrt 5 < 2237 / 1000 := by
    nlinarith only [hb,sq_nonneg (Real.sqrt 5 - 2237/1000)]
  exact ⟨by norm_num,by norm_num,by norm_num,by linarith only [hs.1],
    by linarith only [hl,hs.2],by linarith only [hu,hv]⟩

variable {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop}

theorem bondy (ho : Oriented A)
    (hd : ((2 * Real.sqrt 6 - 3) / 5) * (Fintype.card V : ℝ) ≤ (delta A : ℝ)) :
    Triangle A := by
  apply shen_delta ho
  exact le_trans (mul_le_mul_of_nonneg_right strict_ladder.2.2.2.2.1.le
    (Nat.cast_nonneg _)) hd

theorem caccetta_haggkvist_1978 (ho : Oriented A)
    (hd : ((3 - Real.sqrt 5) / 2) * (Fintype.card V : ℝ) ≤ (delta A : ℝ)) :
    Triangle A := by
  apply bondy ho
  exact le_trans (mul_le_mul_of_nonneg_right strict_ladder.2.2.2.2.2.le
    (Nat.cast_nonneg _)) hd

theorem hladky_kral_norin (ho : Oriented A)
    (hd : 693 * Fintype.card V ≤ 2000 * delta A) : Triangle A := by
  apply triangle_delta ho
  omega

theorem hamburger_haxell_kostochka (ho : Oriented A)
    (hd : 2207 * Fintype.card V ≤ 6250 * delta A) : Triangle A := by
  apply hladky_kral_norin ho
  omega

end Chc
