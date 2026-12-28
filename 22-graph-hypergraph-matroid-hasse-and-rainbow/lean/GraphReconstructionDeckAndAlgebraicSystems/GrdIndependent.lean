import GraphReconstructionDeckAndAlgebraicSystems.GrdProperWeights
import GraphReconstructionDeckAndAlgebraicSystems.GrdDegreeDeck
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

def IndependentPart (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b

noncomputable def stableWeight (k : ℕ) (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact if S.card = k ∧ IndependentPart G S then 1 else 0

theorem stableLocal (k : ℕ) : LocalWeight (V := V) (stableWeight k) := by
  classical
  intro A B p S e
  have t : IndependentPart A S ↔ IndependentPart B (S.map p.toEmbedding) := by
    simp only [IndependentPart, Finset.map_nonempty, Finset.forall_mem_map,
      Equiv.coe_toEmbedding]
    exact and_congr_right fun _ => ⟨
      fun h a ha b hb => (e a ha b hb).not.mp (h a ha b hb),
      fun h a ha b hb => (e a ha b hb).not.mpr (h a ha b hb)⟩
  simp only [stableWeight, Finset.card_map, t]

variable [Fintype V]

theorem edgelessMass (G : SimpleGraph V) :
    dartMass G = 0 ↔ ∀ a b, ¬ G.Adj a b := by
  classical
  constructor
  · intro h a b e
    have t : link G a b ≤ valence G a :=
      Finset.single_le_sum (f := link G a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have u : valence G a ≤ dartMass G :=
      Finset.single_le_sum (f := valence G) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [(link_one _ _ _).mpr e] at t
    omega
  · intro h
    simp [dartMass, valence, link, h]

theorem stableWhole {G H : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (h : SameVDeck G H) (k : ℕ) :
    stableWeight k G Finset.univ = stableWeight k H Finset.univ := by
  classical
  simp only [stableWeight, IndependentPart, Finset.mem_univ, forall_true_left,
    ← edgelessMass, sameMass hn h]

end GraphReconstructionDeckAndAlgebraicSystems
