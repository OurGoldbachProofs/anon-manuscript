import GracefulTreeLabelingAndDecompositions.GtlEdgeCount
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem IsGraceful.sum_lengths [Fintype G.edgeSet] (h : IsGraceful G m f) :
    (∑ e ∈ G.edgeFinset, weight f e) = ∑ i ∈ Finset.range (m+1), i := by
  have a : Set.InjOn (weight f) (↑G.edgeFinset : Set (Sym2 V)) := by
    rw [SimpleGraph.coe_edgeFinset]
    exact distinct_iff.mp h.unique
  have r : Finset.range (m+1) = insert 0 (Finset.Icc 1 m) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  have e := Finset.sum_image (f := fun i : ℕ => i) a
  change (∑ x ∈ spectrum G f, x) = _ at e
  rw [spectrum_of_cover h.bound h.inj h.covers] at e
  rw [r,Finset.sum_insert (by simp),zero_add]
  exact e.symm

theorem IsGraceful.twice_sum [Fintype G.edgeSet] (h : IsGraceful G m f) :
    (∑ e ∈ G.edgeFinset, weight f e) * 2 = (m+1)*m := by
  rw [h.sum_lengths,Finset.sum_range_id_mul_two,Nat.add_sub_cancel]

end GracefulTreeLabelingAndDecompositions
