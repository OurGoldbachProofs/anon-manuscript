import GracefulTreeLabelingAndDecompositions.GtlWeights
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def ends (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => f x + f y,fun _ _ => Nat.add_comm _ _⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem edge_ends_sum {e : Sym2 V} (a : e ∈ G.edgeFinset) :
    ends f e = ∑ x, if x ∈ e then f x else 0 := by
  induction e using Sym2.ind with
  | _ x y =>
    have h : G.Adj x y := SimpleGraph.mem_edgeFinset.mp a
    have r : Finset.univ.filter (fun v => v ∈ s(x,y)) = ({x,y} : Finset V) := by
      ext v
      simp [Sym2.mem_iff]
    rw [← Finset.sum_filter,r,Finset.sum_pair h.ne]
    rfl

theorem degree_ends_sum : (∑ e ∈ G.edgeFinset, ends f e) = ∑ x, G.degree x * f x := by
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ x, if x ∈ e then f x else 0 :=
      Finset.sum_congr rfl (fun _ a => edge_ends_sum a)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter,← SimpleGraph.incidenceFinset_eq_filter,Finset.sum_const,
        SimpleGraph.card_incidenceFinset_eq_degree,smul_eq_mul]

end GracefulTreeLabelingAndDecompositions
