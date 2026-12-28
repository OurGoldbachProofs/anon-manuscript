import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

-- An edge of the matching exchanges its two endpoints. The remaining vertices
-- are fixed. This codes each matching once, with no ordering of its edges.
def AlgMatching (G : SimpleGraph V) (s : Equiv.Perm V) : Prop :=
  Function.Involutive s ∧ ∀ x, s x ≠ x → G.Adj x (s x)

theorem algMatchingIdentity (G : SimpleGraph V) : AlgMatching G 1 :=
  ⟨fun _ => rfl, fun _ hn => (hn rfl).elim⟩

theorem algMatchingExtend {p : V → Prop} [DecidablePred p] (G : SimpleGraph V)
    (s : Equiv.Perm (Subtype p)) :
    AlgMatching G (Equiv.Perm.ofSubtype s) ↔ AlgMatching (G.induce {a | p a}) s := by
  have e (a : Subtype p) :
      Equiv.Perm.ofSubtype s a.val = (s a).val :=
    Equiv.Perm.ofSubtype_apply_of_mem s a.property
  constructor
  · intro h
    constructor
    · intro a
      apply Subtype.ext
      rw [← e, ← e, h.1]
    · intro a hn
      change G.Adj a.val (s a).val
      rw [← e]
      apply h.2
      rw [e]
      exact fun h' => hn (Subtype.ext h')
  · intro h
    constructor
    · intro a
      by_cases ha : p a
      · let x : Subtype p := ⟨a, ha⟩
        change Equiv.Perm.ofSubtype s (Equiv.Perm.ofSubtype s x.val) = x.val
        rw [e, e, h.1]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem s ha]
    · intro a hn
      by_cases ha : p a
      · rw [Equiv.Perm.ofSubtype_apply_of_mem s ha] at hn ⊢
        exact h.2 ⟨a,ha⟩ (fun h' => hn (congrArg Subtype.val h'))
      · exact (hn (Equiv.Perm.ofSubtype_apply_of_not_mem s ha)).elim

variable [Fintype V] [DecidableEq V]

noncomputable def algMatchings (G : SimpleGraph V) : Finset (Equiv.Perm V) := by
  classical
  exact Finset.univ.filter (AlgMatching G)

theorem algMemMatchings (G : SimpleGraph V) (s : Equiv.Perm V) :
    s ∈ algMatchings G ↔ AlgMatching G s := by
  classical
  simp [algMatchings]

noncomputable def algMatchMonomial (n r : ℕ) : Polynomial ℤ :=
  Polynomial.C ((-1 : ℤ) ^ (r / 2)) * Polynomial.X ^ (n-r)

noncomputable def algMatchingPolynomial (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ s ∈ algMatchings G, algMatchMonomial (Fintype.card V) s.support.card

end GraphReconstructionDeckAndAlgebraicSystems
