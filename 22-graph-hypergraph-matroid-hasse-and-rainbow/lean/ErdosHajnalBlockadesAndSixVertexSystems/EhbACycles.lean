import ErdosHajnalBlockadesAndSixVertexSystems.EhbARamsey
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPowers
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V}

theorem no_triangle (h : ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    G.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := (G.is3Clique_iff).mp ht
  exact h x y z hxy hxz hyz

theorem small_cycle_extrema [Finite V] (hn : 4 ≤ Nat.card V)
    (h : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    G.cliqueNum = 2 ∧ G.indepNum = 2 := by
  have hω := clique_free_iff_lt.mp h
  have hα := clique_free_iff_lt.mp hc
  rw [← SimpleGraph.cliqueNum_compl]
  constructor
  · by_contra! he
    have hlt := ramsey_binomial G 1 2 (by omega) (by omega)
    exact (Nat.not_le_of_lt hlt) (le_trans (by decide : (1 + 2).choose 1 ≤ 4) hn)
  · by_contra! he
    have hlt := ramsey_binomial G 2 1 (by omega) (by omega)
    exact (Nat.not_le_of_lt hlt) (le_trans (by decide : (2 + 1).choose 2 ≤ 4) hn)

theorem cycle5_triangle_free : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
  apply no_triangle
  decide +kernel

theorem cycle5_extrema :
    (SimpleGraph.cycleGraph 5).cliqueNum = 2 ∧ (SimpleGraph.cycleGraph 5).indepNum = 2 := by
  apply small_cycle_extrema (by simp) cycle5_triangle_free
  apply no_triangle
  decide +kernel

theorem cycle4_extrema :
    (SimpleGraph.cycleGraph 4).cliqueNum = 2 ∧ (SimpleGraph.cycleGraph 4).indepNum = 2 := by
  apply small_cycle_extrema (by simp)
  all_goals
    apply no_triangle
    decide +kernel

theorem cycle5_ramsey_obstruction :
    InducedFree (SimpleGraph.completeGraph (Fin 3)) (SimpleGraph.cycleGraph 5) ∧
      ¬ (5 : ℝ) ^ (1 / 2 : ℝ) ≤ (SimpleGraph.cycleGraph 5).indepNum := by
  refine ⟨clique_free_iff_induced.mp cycle5_triangle_free, ?_⟩
  rw [cycle5_extrema.2, one_div]
  exact fun h => (by decide : ¬5 ≤ 2 ^ (2 : ℕ))
    ((reciprocal_iff_order (n := 5) (r := 2) (by decide : 0 < 2)).mp (by simpa using h))

theorem cycle5_not_cograph_product : ¬ CliqueProduct (SimpleGraph.cycleGraph 5) := by
  rw [CliqueProduct, Nat.card_fin, SimpleGraph.cliqueNum_compl,
    cycle5_extrema.1, cycle5_extrema.2]
  decide

end Ehb
