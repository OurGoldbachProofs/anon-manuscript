import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- The orbit multiset counts each labelling, including repetitions from symmetries.
def edgeOrbit (S : EdgeFamily V) : Multiset (EdgeFamily V) :=
  Finset.univ.val.map (fun p : Equiv.Perm V => edgeMove p S)

def edgePile (S : EdgeFamily V) : Multiset (Multiset (EdgeFamily V)) :=
  S.val.map (fun e => edgeOrbit (S.erase e))

noncomputable def eDeck (G : SimpleGraph V) := edgePile (edgeFamily G)

def SameEDeck (G H : SimpleGraph V) : Prop := eDeck G = eDeck H

def EdgeReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, SameEDeck G H → Nonempty (G ≃g H)

theorem edgeOrbit_mem (S T : EdgeFamily V) :
    T ∈ edgeOrbit S ↔ ∃ p : Equiv.Perm V, edgeMove p S = T := by
  simp [edgeOrbit]

theorem edgeOrbit_eq (S T : EdgeFamily V) :
    edgeOrbit S = edgeOrbit T ↔ ∃ p : Equiv.Perm V, edgeMove p S = T := by
  constructor
  · intro h
    rw [← edgeOrbit_mem, h, edgeOrbit_mem]
    exact ⟨Equiv.refl _, edgeMove_refl _⟩
  · rintro ⟨p, rfl⟩
    let q : Equiv.Perm (Equiv.Perm V) := Equiv.mulRight p
    have he : Finset.univ.val.map q = (Finset.univ : Finset (Equiv.Perm V)).val := by
      exact congrArg Finset.val (Finset.map_univ_equiv q)
    unfold edgeOrbit
    conv_lhs => rw [← he, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro r _
    exact (edgeMove_trans p r _).symm

theorem edgePile_size (S T : EdgeFamily V) (h : edgePile S = edgePile T) :
    S.card = T.card := by
  simpa [edgePile] using congrArg Multiset.card h

theorem edgeDeck_size {G H : SimpleGraph V} (h : SameEDeck G H) :
    (edgeFamily G).card = (edgeFamily H).card := edgePile_size _ _ h

theorem edgePile_transfer {S T : EdgeFamily V} (h : edgePile S = edgePile T)
    (f : EdgeFamily V → ℤ) :
    (∑ p : Equiv.Perm V, ∑ e ∈ edgeMove p S, f ((edgeMove p S).erase e)) =
    (∑ p : Equiv.Perm V, ∑ e ∈ edgeMove p T, f ((edgeMove p T).erase e)) := by
  let L (C : Multiset (Multiset (EdgeFamily V))) :=
    (C.map fun D => (D.map f).sum).sum
  have hL (A : EdgeFamily V) :
      L (edgePile A) = ∑ p : Equiv.Perm V, ∑ e ∈ edgeMove p A, f ((edgeMove p A).erase e) := by
    simp only [L, edgePile, edgeOrbit, Multiset.map_map, Function.comp_def, edgeMove,
      Finset.sum_map, Finset.map_erase]
    rw [Finset.sum_comm]
    rfl
  rw [← hL, ← hL, h]

end GraphReconstructionDeckAndAlgebraicSystems
