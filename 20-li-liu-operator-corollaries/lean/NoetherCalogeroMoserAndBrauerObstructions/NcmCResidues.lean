import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

variable {p : ℕ} [Fact p.Prime]

theorem residueSquare (h : p ≠ 2) :
    IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p) ∨ IsSquare (-1 : ZMod p) := by
  rw [ZMod.exists_sq_eq_two_iff h, ZMod.exists_sq_eq_neg_two_iff h,
    ZMod.exists_sq_eq_neg_one_iff]
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two h
  omega

theorem sixteenFactorization {R : Type*} [CommRing R] (x : R) :
    x ^ 8 - 16 = (x ^ 2 - 2) * (x ^ 2 + 2) *
      ((x - 1) ^ 2 + 1) * ((x + 1) ^ 2 + 1) := by ring

theorem eighthPowerOfSquares {R : Type*} [CommRing R]
    (h : IsSquare (2 : R) ∨ IsSquare (-2 : R) ∨ IsSquare (-1 : R)) :
    ∃ x : R, x ^ 8 = 16 := by
  rcases h with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
  · exact ⟨a, by rw [show a ^ 8 = (a * a) ^ 4 by ring, ← ha]; norm_num⟩
  · exact ⟨a, by rw [show a ^ 8 = (a * a) ^ 4 by ring, ← ha]; norm_num⟩
  · refine ⟨a + 1, ?_⟩
    apply sub_eq_zero.mp
    rw [sixteenFactorization, add_sub_cancel_right, sq a, ← ha, neg_add_cancel,
      mul_zero, zero_mul]

theorem oddPrimeSixteen (h : p ≠ 2) : ∃ x : ZMod p, x ^ 8 = 16 :=
  eighthPowerOfSquares (residueSquare h)

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
