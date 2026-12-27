import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

def Crosses {V I : Type} (s : Finset V) (p : V → I) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, p x ≠ p y

noncomputable def crossings {V E I : Type} [Fintype E] (A : E → Finset V) (p : V → I) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => Crosses (A e) p)).card

def PartitionBound {V E : Type} [Fintype V] [Fintype E] (A : E → Finset V) (t : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (p : V → I), Function.Surjective p →
    t * (Fintype.card I - 1) ≤ crossings A p

end Tfb
