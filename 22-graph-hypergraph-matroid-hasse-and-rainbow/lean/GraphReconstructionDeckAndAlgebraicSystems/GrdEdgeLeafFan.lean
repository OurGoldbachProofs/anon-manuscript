import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeMass
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgePacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V W : Type}

-- Adjoin an arbitrary number of new leaves to one vertex, retaining every core edge.
def edgeLeafFan (G : SimpleGraph V) (x : V) (W : Type) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr _ => a = x
    | .inr _, .inl a => a = x
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (a|a) (b|b) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (a|a)
    · exact G.loopless.irrefl _
    · exact id

def edgeLeafPerm (V : Type) (p : Equiv.Perm W) : Equiv.Perm (V ⊕ W) :=
  Equiv.sumCongr (Equiv.refl V) p

theorem edgeLeafPerm_injective : Function.Injective (edgeLeafPerm V (W := W)) := by
  intro p q hp
  ext w
  exact Sum.inr.inj (congrArg (fun r : Equiv.Perm (V ⊕ W) => r (.inr w)) hp)

theorem edgeLeafPerm_stable (G : SimpleGraph V) (x : V) (p : Equiv.Perm W)
    (a b : V ⊕ W) : (edgeLeafFan G x W).Adj (edgeLeafPerm V p a) (edgeLeafPerm V p b) ↔
      (edgeLeafFan G x W).Adj a b := by
  cases a <;> cases b <;> exact Iff.rfl

def edgeLeafPair (x : V) (W : Type) : W ↪ Sym2 (V ⊕ W) where
  toFun w := s(.inl x,.inr w)
  inj' := by
    intro a b he
    exact Sum.inr.inj (Sym2.congr_right.mp he)

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem edgeLeafFan_aut (G : SimpleGraph V) (x : V) :
    (Fintype.card W).factorial ≤ edgeAutCount (edgeFamily (edgeLeafFan G x W)) := by
  rw [← Fintype.card_perm (α := W)]
  exact edgeAutCount_lower _ (edgeLeafPerm V) edgeLeafPerm_injective (edgeLeafPerm_stable G x)

omit [DecidableEq V] [DecidableEq W] in
theorem edgeLeafFan_lower (G : SimpleGraph V) (x : V) :
    Fintype.card W ≤ (edgeFamily (edgeLeafFan G x W)).card := by
  rw [← Finset.card_univ, ← Finset.card_map (edgeLeafPair x W)]
  apply Finset.card_le_card
  intro e he
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp he
  exact (edgeFamily_adj (edgeLeafFan G x W) (.inl x) (.inr w)).mpr rfl

end GraphReconstructionDeckAndAlgebraicSystems
