import GraphMatroidCore.CharTwoLift
import GraphMatroidCore.MatroidParity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace GraphMatroid
open Polynomial Matrix

theorem triangle (x y z : Bit) : (x - y) * (y - z) * (z - x) = 0 := by
  rcases bitCases x with a | a <;> rcases bitCases y with b | b <;>
    rcases bitCases z with c | c <;> rw [a, b, c] <;> decide

theorem oddCut (x y z : Bit) (h : x + y + z = 0) : x = 0 ∨ y = 0 ∨ z = 0 := by
  by_contra! hn
  rw [(bitCases x).resolve_left hn.1, (bitCases y).resolve_left hn.2.1,
    (bitCases z).resolve_left hn.2.2] at h
  exact (by decide : (1 : Bit) + 1 + 1 ≠ 0) h

theorem outdegreeLists : (2 : ℤ) ≠ 0 ∧
    ¬ ∃ x : Fin 4 → Bit, (∀ i, x i = 0) ∧ ∀ i, x i ≠ x (i + 1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, hx, he⟩
  exact he 0 ((hx _).trans (hx _).symm)

theorem binaryVanish : vanish Bit = X * (X + 1) := by
  rw [vanish, show Fintype.card Bit = 2 from ZMod.card 2, sub_eq_add_neg, CharTwo.neg_eq]
  ring

/-- A three-leaf star with boundary colours 0, 0, 1. -/
theorem pinnedStar : jet (X * (X + 1) * X : Bit[X]) ≠ 0 ∧
    ∀ x : Bit, x * (x + 1) * x = 0 := by
  rw [← binaryVanish]
  refine ⟨jetSharp.1, ?_⟩
  intro x
  rcases bitCases x with h | h <;> rw [h] <;> decide

theorem constantStar : jet (X * (X + 1) : Bit[X]) = 0 ∧
    (X * (X + 1) : Bit[X]) ≠ 0 := by
  rw [← binaryVanish]
  refine ⟨?_, vanishNe⟩
  simpa using jetProduct (1 : Bit[X])

/-- The reduced Laplacian of a two-edge star with one fixed parallel copy. -/
theorem parallelStar (z : Bit[X]) :
    (!![z, 0; 0, z+1] : Matrix (Fin 2) (Fin 2) Bit[X]).det = z * (z + 1) := by
  rw [det_fin_two]
  simp

theorem rankThreeStar :
    jet ((!![X, 0, 0; 0, X + 1, 0; 0, 0, X] : Matrix (Fin 3) (Fin 3) Bit[X]).det) ≠ 0 := by
  rw [det_fin_three]
  simpa using pinnedStar.1

/-- Two simultaneous first derivatives miss the mixed term. -/
theorem mixedCorrection :
    (X * (X + 1) * X + vanish Bit * (X * (X + 1)) +
      vanish Bit * X : Bit[X]) ≠ 0 := by
  rw [← binaryVanish]
  have h : ∀ a b : Bit[X], a * b + a * a + a * b = a * a := by
    intro a b
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rw [h]
  exact mul_ne_zero vanishNe vanishNe

/-- Two colours, two singleton rows in each of two disjoint perfect matchings. -/
theorem noRainbowPair (a b : Bit) : a = b ∨ a = b + 1 := by
  rcases bitCases a with h | h <;> rcases bitCases b with g | g <;> rw [h, g] <;> decide

/-- Two individually feasible parity blocks need not have common independent columns. -/
theorem noCommonPair :
    (∃ a : Bit, a = 0) ∧ (∃ a : Bit, a = 1) ∧ ¬∃ a : Bit, a = 0 ∧ a = 1 := by
  exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, fun ⟨_, h, g⟩ => zero_ne_one (h.symm.trans g)⟩

end GraphMatroid

namespace GraphMatroid
open Matrix

/-- Three bundles of two edges of a rooted triangle. -/
def switches (a b c : Bit) : Matrix (Fin 2) (Fin 2) Bit :=
  !![a + b, 1 + b + c; 1 + b + c, a + c]

theorem triangleSwitch (a b c : Bit) :
    (switches a b c).det ≠ 0 ↔ a = b ∧ b = c := by
  rw [switches, det_fin_two]
  rcases bitCases a with ha | ha <;> rcases bitCases b with hb | hb <;>
    rcases bitCases c with hc | hc <;> rw [ha, hb, hc] <;> decide

end GraphMatroid
