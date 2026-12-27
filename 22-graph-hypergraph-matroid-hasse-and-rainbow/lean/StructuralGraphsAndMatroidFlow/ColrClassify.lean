module

public import StructuralGraphsAndMatroidFlow.ColrSharpness
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical


open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem brooks_exception_iff (h : G.Connected) :
    G.chromaticNumber = ↑G.maxDegree + 1 ↔
      G = ⊤ ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (cycleGraph (2*k + 1) ≃g G) := by
  constructor
  · intro he
    by_contra! h'
    have hu := brooks_of_not_odd_cycle h h'.1 (fun k hk ⟨f⟩ => (h'.2 k hk).false f)
    rw [he] at hu
    exact lt_irrefl _ ((ENat.add_one_le_iff (by simp)).mp hu)
  rintro (rfl | ⟨k, hk, ⟨f⟩⟩)
  · have : Nonempty V := h.nonempty
    obtain ⟨v, hv⟩ := (⊤ : SimpleGraph V).exists_maximal_degree_vertex
    rw [← ncard_neighborSet, neighborSet_top] at hv
    have ed : ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by simp [Set.ncard_compl, Nat.card_eq_fintype_card]
    rw [chromaticNumber_top, hv, ed, ← ENat.natCast_one, ← ENat.natCast_add,
      Nat.sub_add_cancel Fintype.card_pos]
  obtain ⟨hd, hc⟩ := odd_cycle_wall k hk
  rw [← chromaticNumber_congr f, ← f.maxDegree_eq, hd, hc]
  norm_num

theorem chromaticIndex_bounds (G : SimpleGraph V) [DecidableRel G.Adj] :
    ↑G.maxDegree ≤ G.lineGraph.chromaticNumber ∧
    G.lineGraph.chromaticNumber ≤ ↑G.maxDegree + 1 := by
  refine ⟨le_chromaticNumber_iff_colorable.mpr ?_, vizing_lineGraph G⟩
  intro d hd
  obtain ⟨c, hc⟩ := lineGraph_colorable.mp hd
  apply G.maxDegree_le_of_forall_degree_le
  intro x
  rw [← card_range d, ← card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn (c x)
  · exact fun _ hy => mem_range.mpr (hc.2.1 _ _ ((G.mem_neighborFinset ..).mp hy))
  exact fun _ hy _ hz => hc.2.2 _ _ _ ((G.mem_neighborFinset ..).mp hy)
    ((G.mem_neighborFinset ..).mp hz)

end StructuralGraphsAndMatroidFlow
