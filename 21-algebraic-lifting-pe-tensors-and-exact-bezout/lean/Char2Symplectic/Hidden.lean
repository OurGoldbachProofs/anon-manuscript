import Char2Symplectic.SevenPorts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian.Seven
open scoped symmDiff
variable {H : Type*}

/-- The two exchanged sets have to be feasible for the same partner. -/
def simultaneous {I : Type*} (E : Set I → Prop) : Prop :=
  ∀ ⦃X Y⦄, E X → E Y → ∀ i ∈ X ∆ Y,
    ∃ j ∈ X ∆ Y, E (X ∆ {i,j}) ∧ E (Y ∆ {i,j})

def visible (X : Set (Fin 7 ⊕ H)) : Set (Fin 7) := Sum.inl ⁻¹' X

def project (E : Set (Fin 7 ⊕ H) → Prop) (S : Set (Fin 7)) : Prop :=
  ∃ X, E X ∧ visible X = S

theorem visibleFlip (X : Set (Fin 7 ⊕ H)) (i j : Fin 7) :
    visible (X ∆ {Sum.inl i,Sum.inl j}) = visible X ∆ {i,j} := by
  ext a
  simp [visible,Set.mem_symmDiff]

theorem hiddenFlip (X : Set (Fin 7 ⊕ H)) (i : Fin 7) (j : H) :
    visible (X ∆ {Sum.inl i,Sum.inr j}) = visible X ∆ {i} := by
  ext a
  simp [visible,Set.mem_symmDiff]

theorem afterHiding (E : Set (Fin 7 ⊕ H) → Prop) (law : simultaneous E) :
    simultaneous (project E) := by
  rintro _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩ i hi
  have atPort (a : Fin 7) : Sum.inl a ∈ X ∆ Y ↔ a ∈ visible X ∆ visible Y := by
    simp [visible,Set.mem_symmDiff]
  obtain ⟨j,hj,ha,hb⟩ := law hx hy _ ((atPort i).mpr hi)
  cases j with
  | inl j =>
    exact ⟨j,(atPort j).mp hj,⟨_,ha,visibleFlip ..⟩,⟨_,hb,visibleFlip ..⟩⟩
  | inr j =>
    refine ⟨i,hi,⟨_,ha,?_⟩,⟨_,hb,?_⟩⟩ <;> rw [hiddenFlip,Set.pair_eq_singleton]

/-- The mask test uses only seven entries, regardless of hidden cardinality. -/
theorem noProjection (R : Set (Fin 7) → Prop) (yes : R (ports 0)) (other : R (ports 31))
    (no : ∀ x ∈ [16,20,24,13,14], ¬R (ports x))
    (E : Set (Fin 7 ⊕ H) → Prop) (law : simultaneous E) (rep : R = project E) : False := by
  have h : simultaneous R := rep.symm ▸ afterHiding E law
  have table : ∀ j : Fin 7, diff 0 31 j →
      flip 0 4 j ∈ [16,20,24,13,14] ∨ flip 31 4 j ∈ [16,20,24,13,14] := by
    unfold diff flip
    decide
  obtain ⟨j,hj,a,b⟩ := h yes other 4 ((atDiff ..).mpr (by unfold diff; decide))
  rw [← atFlip] at a b
  rcases table j ((atDiff ..).mp hj) with bad|bad
  · exact no _ bad a
  exact no _ bad b

end Char2Symplectic.Hermitian.Seven
