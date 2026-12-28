import GracefulTreeLabelingAndDecompositions.GtlEdgeCount
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem cycle_degree {n : ℕ} (p : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).degree v = 2 := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+3 := ⟨n-3,by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

theorem cycle_edges {n : ℕ} (p : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).edgeFinset.card = n := by
  have h := (SimpleGraph.cycleGraph n).sum_degrees_eq_twice_card_edges
  simp only [cycle_degree p,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

theorem cycle_adj {n : ℕ} (p : 3 ≤ n) {x y : Fin n} :
    (SimpleGraph.cycleGraph n).Adj x y ↔
      x.val+1 = y.val ∨ y.val+1 = x.val ∨
      (x.val+1 = n ∧ y.val = 0) ∨ (y.val+1 = n ∧ x.val = 0) := by
  rw [SimpleGraph.cycleGraph_adj']
  have e := Fin.coe_int_sub_eq_ite x y
  have d := Fin.coe_int_sub_eq_ite y x
  split_ifs at e d <;> omega

end GracefulTreeLabelingAndDecompositions
