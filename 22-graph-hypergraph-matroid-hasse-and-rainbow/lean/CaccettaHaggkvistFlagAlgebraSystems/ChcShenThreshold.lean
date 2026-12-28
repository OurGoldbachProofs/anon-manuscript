import CaccettaHaggkvistFlagAlgebraSystems.ChcShenSum
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Shen's oriented triangle theorem. This branch uses the finite counting
argument from the outline in Hamburger–Haxell–Kostochka, §3. -/

namespace Shen

theorem coefficient_pos : (0 : ℝ) < 3 - Real.sqrt 7 := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  nlinarith only [hs, sq_nonneg (Real.sqrt 7 - 3)]

theorem coefficient_quadratic :
    (3 - Real.sqrt 7) ^ 2 - 6 * (3 - Real.sqrt 7) + 2 = 0 := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  linarith only [hs]

theorem coefficient_interval :
    354248 / (1000000 : ℝ) < 3 - Real.sqrt 7 ∧
      3 - Real.sqrt 7 < 354249 / (1000000 : ℝ) := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 7
  constructor
  · nlinarith only [hs, sq_nonneg (Real.sqrt 7 - 2645752 / 1000000)]
  · by_contra! h
    have hu : Real.sqrt 7 ≤ 2645751 / 1000000 := by linarith only [h]
    have hh := mul_self_le_mul_self hp hu
    linarith only [hs, hh]

theorem local_triangle {V : Type} {A : V → V → Prop} {s : Finset V}
    (ho : Oriented A) (hs : s.Nonempty) (hd : Reaches A s (3 - Real.sqrt 7)) :
    Triangle A :=
  coefficient_forces_triangle ho hs hd coefficient_pos
    (by linarith only [Real.sqrt_nonneg 7]) coefficient_quadratic.le

end Shen

variable {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop}

theorem shen_triangle (ho : Oriented A)
    (hd : ∀ x, (3 - Real.sqrt 7) * (Fintype.card V : ℝ) ≤ ((out A x).card : ℝ)) :
    Triangle A := by
  apply Shen.local_triangle ho Finset.univ_nonempty
  intro x _
  rw [Finset.card_univ]
  exact hd x

theorem shen_delta (ho : Oriented A)
    (hd : (3 - Real.sqrt 7) * (Fintype.card V : ℝ) ≤ (delta A : ℝ)) : Triangle A :=
  shen_triangle ho fun x => hd.trans (Nat.cast_le.mpr (minOut_delta A x))

end Chc
