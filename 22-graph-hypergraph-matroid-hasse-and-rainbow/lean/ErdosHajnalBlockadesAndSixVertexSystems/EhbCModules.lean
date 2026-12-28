import ErdosHajnalBlockadesAndSixVertexSystems.EhbCGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V U : Type} {G : SimpleGraph V} {J : SimpleGraph U}

/-- A proper homogeneous vertex set containing at least two vertices. -/
def HasModule (H : SimpleGraph V) : Prop :=
  ∃ S : Set V, (∃ i ∈ S, ∃ j ∈ S, i ≠ j) ∧ (∃ k, k ∉ S) ∧
    ∀ k, k ∉ S → ∀ i ∈ S, ∀ j ∈ S, H.Adj k i ↔ H.Adj k j

def IsPrime (H : SimpleGraph V) : Prop := ¬ HasModule H

theorem module_pull (e : SimpleGraph.Iso J G) (h : HasModule G) : HasModule J := by
  obtain ⟨S, ⟨i, hi, j, hj, ne⟩, ⟨k, hk⟩, a⟩ := h
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  obtain ⟨z, rfl⟩ := e.surjective k
  refine ⟨e ⁻¹' S, ⟨x, hi, y, hj, fun q => ne (congrArg e q)⟩, ⟨z, hk⟩, ?_⟩
  intro w hw u hu v hv
  exact e.map_adj_iff.symm.trans ((a _ hw _ hu _ hv).trans e.map_adj_iff)

theorem prime_iso (e : SimpleGraph.Iso J G) : IsPrime J ↔ IsPrime G :=
  not_congr ⟨module_pull e.symm, module_pull e⟩

theorem module_complement (h : HasModule G) : HasModule Gᶜ := by
  obtain ⟨S, d, t, a⟩ := h
  refine ⟨S, d, t, ?_⟩
  intro k hk i hi j hj
  have ki : k ≠ i := fun e => hk (e.symm ▸ hi)
  have kj : k ≠ j := fun e => hk (e.symm ▸ hj)
  rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, and_iff_right ki, and_iff_right kj, a k hk i hi j hj]

theorem prime_complement : IsPrime Gᶜ ↔ IsPrime G :=
  not_congr ⟨fun h => by simpa only [compl_compl] using module_complement h, module_complement⟩

end Ehb
