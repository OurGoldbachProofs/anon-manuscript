import GracefulTreeLabelingAndDecompositions.GtlEdgeCount
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem edge_budget [Finite V] (h : IsGraceful G m f) : G.edgeSet.ncard = m := by
  classical
  let := Fintype.ofFinite V
  change Nat.card G.edgeSet = m
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,h.edge_count]

theorem graceful_of_budget [Finite V] (c : G.edgeSet.ncard ≤ m)
    (b : ∀ x, f x ≤ m) (i : Function.Injective f) (s : Covers G m f) :
    IsGraceful G m f := by
  classical
  let := Fintype.ofFinite V
  change Nat.card G.edgeSet ≤ m at c
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] at c
  have l : (spectrum G f).card ≤ G.edgeFinset.card := Finset.card_image_le
  rw [spectrum_of_cover b i s,Nat.card_Icc] at l
  exact graceful_of_cover (by omega) b i s

theorem budget_union {X Y Z : Type} [Finite X] [Finite Y] [Finite Z]
    {s : Set X} {t : Set Y} {A : Set Z} {f : X → Z} {g : Y → Z}
    (e : A ⊆ (f '' s) ∪ (g '' t)) : A.ncard ≤ s.ncard + t.ncard :=
  (Set.ncard_le_ncard e).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le))

theorem hits_all [Fintype V] (h : IsGraceful G m f) (c : Fintype.card V = m+1)
    {a : ℕ} (b : a ≤ m) : ∃ x, f x = a := by
  let g : V → Fin (m+1) := fun x => ⟨f x,Nat.lt_succ_of_le (h.bound x)⟩
  have s : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ e => h.inj (congrArg Fin.val e),by rw [c,Fintype.card_fin]⟩
  obtain ⟨x,e⟩ := s.2 ⟨a,Nat.lt_succ_of_le b⟩
  exact ⟨x,congrArg Fin.val e⟩

end GracefulTreeLabelingAndDecompositions
