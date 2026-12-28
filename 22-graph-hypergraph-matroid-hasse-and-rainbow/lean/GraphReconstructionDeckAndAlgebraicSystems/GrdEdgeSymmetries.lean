import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem edgeMove_stable (G : SimpleGraph V) (p : Equiv.Perm V) :
    edgeMove p (edgeFamily G) = edgeFamily G ↔
      ∀ a b, G.Adj (p a) (p b) ↔ G.Adj a b := by
  constructor
  · intro h a b
    rw [← edgeFamily_adj, ← h, ← edgeFamily_adj]
    exact edgeMove_mem p _ s(a,b)
  · intro h
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨x, rfl⟩ := p.surjective a
      obtain ⟨y, rfl⟩ := p.surjective b
      change Sym2.map p s(x,y) ∈ _ ↔ _
      rw [edgeMove_mem, edgeFamily_adj, edgeFamily_adj]
      exact (h x y).symm

def edgeAutEquiv (G : SimpleGraph V) :
    {p : Equiv.Perm V // edgeMove p (edgeFamily G) = edgeFamily G} ≃ (G ≃g G) where
  toFun p := ⟨p.val, fun {a b} => (edgeMove_stable G p.val).mp p.property a b⟩
  invFun f := ⟨f.toEquiv, (edgeMove_stable G _).mpr (fun _ _ => f.map_rel_iff)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem edgeAutCount_eq (G : SimpleGraph V) :
    edgeAutCount (edgeFamily G) = Nat.card (G ≃g G) := by
  rw [← Nat.card_congr (edgeAutEquiv G), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem edgeAutCount_le (A : EdgeFamily V) :
    edgeAutCount A ≤ (Fintype.card V).factorial := by
  rw [← Fintype.card_perm (α := V)]
  exact (Finset.card_filter_le _ _).trans (Finset.card_univ.le)

theorem edgeAutCount_lower {X : Type} [Fintype X] (G : SimpleGraph V)
    (f : X → Equiv.Perm V) (hi : Function.Injective f)
    (hf : ∀ x a b, G.Adj (f x a) (f x b) ↔ G.Adj a b) :
    Fintype.card X ≤ edgeAutCount (edgeFamily G) := by
  rw [edgeAutCount, ← Fintype.card_subtype]
  exact Fintype.card_le_of_injective
    (fun x => ⟨f x, (edgeMove_stable G _).mpr (hf x)⟩)
    (fun _ _ he => hi (congrArg Subtype.val he))

end GraphReconstructionDeckAndAlgebraicSystems
