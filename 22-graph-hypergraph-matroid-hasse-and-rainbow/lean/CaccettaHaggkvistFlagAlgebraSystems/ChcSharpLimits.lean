import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpDensity
import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpTowerDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Linking the two explicit graph families to their real degree densities. -/

namespace Sharp

variable {r : ℕ}

theorem tower_density_eq (hr : 0 < r) (k : ℕ) :
    (delta (tower r k) : ℝ) / Fintype.card (Words r k) = density r ((r + 1) ^ k) := by
  rw [tower_delta hr, words_card]
  rfl

theorem tower_order_tendsto (hr : 0 < r) :
    Filter.Tendsto (fun k : ℕ => (r + 1) ^ k) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b, fun k hk => ?_⟩
  exact hk.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))

theorem tower_limit (hr : 0 < r) :
    Filter.Tendsto (fun k => (delta (tower r k) : ℝ) / Fintype.card (Words r k))
      Filter.atTop (nhds (1 / (r : ℝ))) := by
  simp only [tower_density_eq hr]
  exact (density_limit hr).comp (tower_order_tendsto hr)

theorem triangle_limit :
    Filter.Tendsto (fun k => (delta (tower 3 k) : ℝ) / Fintype.card (Words 3 k))
      Filter.atTop (nhds (1 / 3 : ℝ)) := by
  simpa using tower_limit (r := 3) (by decide)

theorem triangle_coefficient_fails {c : ℝ} (hc : c < 1 / 3) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Fin n → Fin n → Prop,
      Oriented A ∧ VertexTransitive A ∧ ¬ Triangle A ∧
      ∀ x, c * n < ((out A x).card : ℝ) := by
  obtain ⟨N, hN⟩ := every_smaller_coefficient_fails (c := c) (r := 3) (by decide)
    (by simpa using hc)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨A, ha, ht, hs, hd⟩ := hN n hn
  exact ⟨A, ha, ht, fun h => hs (triangle_short h), hd⟩

end Sharp

end Chc
