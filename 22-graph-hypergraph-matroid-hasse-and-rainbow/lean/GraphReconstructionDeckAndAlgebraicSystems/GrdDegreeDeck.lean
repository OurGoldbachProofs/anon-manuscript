import GraphReconstructionDeckAndAlgebraicSystems.GrdValence
import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

theorem massSum [DecidableEq V] (G : SimpleGraph V) :
    (∑ v, cardMass G v) + dartMass G + dartMass G = Fintype.card V * dartMass G := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => cardMass_restore G v
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    dartMass] using h

theorem sameMass (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H) : dartMass G = dartMass H := by
  classical
  obtain ⟨p, hp⟩ := h
  have t := Fintype.sum_equiv p _ _ fun v => cardMass_paired (hp v)
  have eg := massSum G
  have eh := massSum H
  have en : Fintype.card V = Fintype.card V - 2 + 2 := by omega
  rw [t, en, Nat.add_mul, two_mul] at eg
  rw [en, Nat.add_mul, two_mul] at eh
  exact Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card V - 2 by omega) (by omega)

theorem edgeCount_vDeck [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H) : G.edgeFinset.card = H.edgeFinset.card := by
  have t := sameMass hn h
  rw [dartMass_eq, dartMass_eq] at t
  omega

theorem deletedDegree (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H)
    {v w : V} (e : CardIso G H v w) : valence G v = valence H w := by
  classical
  have a := cardMass_restore G v
  rw [cardMass_paired e, sameMass hn h] at a
  have b := cardMass_restore H w
  omega

theorem degreeSequence (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H) :
    Finset.univ.val.map (valence G) = Finset.univ.val.map (valence H) := by
  obtain ⟨p, hp⟩ := h
  exact (labelMultiset _ _).mpr ⟨p, fun v => deletedDegree hn ⟨p, hp⟩ (hp v)⟩

end GraphReconstructionDeckAndAlgebraicSystems
