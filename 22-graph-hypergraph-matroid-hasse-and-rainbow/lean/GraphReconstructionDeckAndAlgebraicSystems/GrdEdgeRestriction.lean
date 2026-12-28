import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeInversion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- Equality of containment counts on every subpattern gives equality for arbitrary
-- functions of the visible edge set. Only the finite ambient set S is inspected.
theorem edgeSlice_integral (A S : EdgeFamily V) (f : EdgeFamily V → ℤ) :
    (∑ p : Equiv.Perm V, f (edgeMove p A ∩ S)) =
      ∑ T ∈ S.powerset, edgeSlices A S T * f T := by
  simp only [edgeSlices, Finset.sum_mul]
  rw [Finset.sum_comm (s := S.powerset)]
  apply Finset.sum_congr rfl
  intro p _
  simp [edgeSlice, ite_mul, Finset.mem_powerset ]

theorem edgeRestriction_eq {A B S : EdgeFamily V}
    (h : ∀ U ⊆ S, edgeHits A U = edgeHits B U) (f : EdgeFamily V → ℤ) :
    (∑ p : Equiv.Perm V, f (edgeMove p A ∩ S)) =
      ∑ p : Equiv.Perm V, f (edgeMove p B ∩ S) := by
  rw [edgeSlice_integral, edgeSlice_integral]
  exact Finset.sum_congr rfl fun T _ => by rw [edgeSlices_eq h]

theorem edgeRestriction_proper {A B S : EdgeFamily V} (h : edgePile A = edgePile B)
    (ha : ∀ p : Equiv.Perm V, ¬edgeMove p A ⊆ S)
    (hb : ∀ p : Equiv.Perm V, ¬edgeMove p B ⊆ S)
    (f : EdgeFamily V → ℤ) :
    (∑ p : Equiv.Perm V, f (edgeMove p A ∩ S)) =
      ∑ p : Equiv.Perm V, f (edgeMove p B ∩ S) := by
  apply edgeRestriction_eq
  intro U hu
  by_cases hl : U.card < A.card
  · exact edgeHits_eq h hl
  · have hz (X : EdgeFamily V) (hx : X.card = A.card)
        (hn : ∀ p : Equiv.Perm V, ¬edgeMove p X ⊆ S) : edgeHits X U = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      apply ite_eq_right
      intro hle
      have he := Finset.eq_of_subset_of_card_le hle
        ((edgeMove_size p X).le.trans (hx.le.trans (le_of_not_gt hl)))
      exact hn p (he ▸ hu)
    rw [hz A rfl ha, hz B (edgePile_size A B h).symm hb]

end GraphReconstructionDeckAndAlgebraicSystems
