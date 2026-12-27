import TutteFlowBoundaryPotentialSystems.TfbCore
import TutteFlowBoundaryPotentialSystems.TfbCharges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def spanEdges (G : Network V E) (X : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.src e ∈ X ∧ G.tgt e ∈ X ∧ G.src e ≠ G.tgt e)

def rim (G : Network V E) (X : Finset V) : Finset E :=
  Finset.univ.filter (fun e => ¬(G.src e ∈ X ↔ G.tgt e ∈ X))

def deg (G : Network V E) (v : V) : ℕ := (rim G {v}).card

def Thin (G : Network V E) : Prop := ∀ a b : V, (spanEdges G {a,b}).card ≤ 1

def Solid (G : Network V E) (X : Finset V) : Prop :=
  ∀ b : V → ZMod 3, (∀ v, v ∉ X → b v = 0) → ∑ v, b v = 0 →
    ∃ f : E → ZMod 3, (∀ e ∈ spanEdges G X, f e ≠ 0) ∧
      (∑ e ∈ spanEdges G X, col (edge G e) (f e)) = b

def bill (a b : ℕ) : ℤ := toll (a : ℤ) b + toll (b : ℤ) a

def localCost (G : Network V E) (X : Finset V) : ℤ :=
  ∑ e ∈ spanEdges G X, bill (deg G (G.src e)) (deg G (G.tgt e))

def ShoreStep (mark : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (X : Finset V) (K : ℕ), Thin G → 4 ≤ X.card →
    (∀ v ∈ X, 4 ≤ deg G v) → (rim G X).card ≤ 5 →
    (∀ S ⊂ X, (spanEdges G S).Nonempty → (spanEdges G Sᶜ \ spanEdges G Xᶜ).Nonempty → K ≤ (rim G S).card) →
    min 20 mark ≤ K →
    (localCost G X + 3420 * (rim G X).card < 72675 ∨ mark ≤ K) → Solid G X

end Tfb
