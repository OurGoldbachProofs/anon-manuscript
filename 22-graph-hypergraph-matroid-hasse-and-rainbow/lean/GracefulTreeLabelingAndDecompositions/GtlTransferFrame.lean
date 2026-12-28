import GracefulTreeLabelingAndDecompositions.GtlWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

variable {H : SimpleGraph V} {a b : V} {S : V → Prop}

-- Stubs at a can be detached along with arbitrary hanging subtrees.
def stubs (a : V) (S : V → Prop) (e : Sym2 V) : Prop := ∃ x, S x ∧ e = s(a,x)

structure Shift (G H : SimpleGraph V) (a b : V) (S : V → Prop) : Prop where
  old : ∀ x, S x → G.Adj a x
  fresh : ∀ x, S x → ¬G.Adj b x
  edges : ∀ e, e ∈ H.edgeSet ↔ (e ∈ G.edgeSet ∧ ¬stubs a S e) ∨ stubs b S e

theorem shift_adj (s : Shift G H a b S) {x : V} (p : S x) : H.Adj b x :=
  (s.edges s(b,x)).mpr (Or.inr ⟨x,p,rfl⟩)

theorem shift_disjoint (s : Shift G H a b S) {x : V} (p : S x) :
    ¬stubs b S s(a,x) := by
  rintro ⟨y,q,e⟩
  have m : s(a,x) ∈ G.edgeSet := s.old x p
  rw [e] at m
  exact s.fresh y q m

theorem shift_deleted (s : Shift G H a b S) {x : V} (p : S x) : ¬H.Adj a x := by
  intro d
  rcases (s.edges s(a,x)).mp d with h | h
  · exact h.2 ⟨x,p,rfl⟩
  · exact shift_disjoint s p h

theorem shift_weight {x y : V} (e : f x + f y = f a + f b) :
    weight f s(a,x) = weight f s(b,y) := by
  rw [weight_pair,weight_pair]
  unfold gap
  omega

def Balanced (f : V → ℕ) (a b : V) (S : V → Prop) : Prop :=
  ∀ x, S x → ∃ y, S y ∧ f x + f y = f a + f b

end GracefulTreeLabelingAndDecompositions
