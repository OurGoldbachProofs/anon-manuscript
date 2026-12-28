import GracefulTreeLabelingAndDecompositions.GtlWeights
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem spectrum_of_cover [Fintype G.edgeSet] (b : ∀ x, f x ≤ m)
    (i : Function.Injective f) (s : Covers G m f) : spectrum G f = Finset.Icc 1 m := by
  apply Finset.Subset.antisymm (spectrum_subset b i)
  intro d h
  obtain ⟨p,q⟩ := Finset.mem_Icc.mp h
  exact mem_spectrum.mpr (s d p q)

theorem IsGraceful.edge_count [Fintype G.edgeSet] (h : IsGraceful G m f) :
    G.edgeFinset.card = m := by
  rw [← spectrum_card.mpr h.unique,spectrum_of_cover h.bound h.inj h.covers,Nat.card_Icc]
  omega

theorem graceful_of_cover [Fintype G.edgeSet] (c : G.edgeFinset.card = m)
    (b : ∀ x, f x ≤ m) (i : Function.Injective f) (s : Covers G m f) :
    IsGraceful G m f := by
  refine ⟨b,i,s,spectrum_card.mp ?_⟩
  rw [spectrum_of_cover b i s,c,Nat.card_Icc]
  omega

theorem graceful_of_distinct [Fintype G.edgeSet] (c : G.edgeFinset.card = m)
    (b : ∀ x, f x ≤ m) (i : Function.Injective f) (s : Distinct G f) :
    IsGraceful G m f := by
  have h : spectrum G f = Finset.Icc 1 m := by
    apply Finset.eq_of_subset_of_card_le (spectrum_subset b i)
    rw [spectrum_card.mpr s,c,Nat.card_Icc]
    omega
  refine ⟨b,i,?_,s⟩
  intro d p q
  exact mem_spectrum.mp (h.symm ▸ Finset.mem_Icc.mpr ⟨p,q⟩ : d ∈ spectrum G f)

theorem IsGraceful.tree [Fintype V] (h : IsGraceful G m f) (c : Fintype.card V = m+1)
    (e : G.Connected) : G.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,h.edge_count,c]
  exact ⟨e,rfl⟩

end GracefulTreeLabelingAndDecompositions
