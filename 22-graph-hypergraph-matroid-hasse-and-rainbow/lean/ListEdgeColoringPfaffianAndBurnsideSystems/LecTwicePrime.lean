import ListEdgeColoringPfaffianAndBurnsideSystems.LecCubeValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Layers

theorem exact_unordered {p : ℕ} [Fact p.Prime] (ho : Odd p) :
    (p : ℤ) ∣ Rounds.signed (Fin (2 * p - 1)) ∧
    ¬ (p : ℤ)^2 ∣ Rounds.signed (Fin (2 * p - 1)) := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  refine ⟨Rounds.odd_dvd ho (by rw [Fintype.card_fin]; omega), ?_⟩
  intro bad
  apply (exact_ordered ho).2
  rw [board_sum, dvd_neg, show (p : ℤ)^3 = p * (p : ℤ)^2 by ring]
  apply mul_dvd_mul _ bad
  rw [Int.natCast_dvd_natCast]
  exact Nat.dvd_factorial (by omega) (by omega)

end Layers

/-- Ordered weighted Burnside on two vertex layers and one color layer. -/
theorem twice_prime {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) :
    Complete.Thresholds (2 * p - 1) k := by
  have : Fact p.Prime := ⟨hp⟩
  apply Layers.board_paint
  intro h
  exact (Layers.exact_ordered ho).2 (by rw [h]; exact dvd_zero _)

end Lec
