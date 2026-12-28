import Mathlib.Data.Fintype.Pi
import GraphReconstructionDeckAndAlgebraicSystems.GrdKelly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

-- Recover the sum of any weight depending only on adjacencies among the values
-- taken by a tuple. Repeated vertices are allowed and use their actual support.
def algTupleWeight (w : SimpleGraph V → (I → V) → ℕ) (G : SimpleGraph V)
    (S : Finset V) : ℕ :=
  ∑ f : I → V, if Finset.univ.image f = S then w G f else 0

theorem algTupleTotal (w : SimpleGraph V → (I → V) → ℕ) (G : SimpleGraph V) :
    (∑ S, algTupleWeight w G S) = ∑ f, w G f := by
  simp only [algTupleWeight]
  rw [Finset.sum_comm]
  simp

theorem algTupleVanish (w : SimpleGraph V → (I → V) → ℕ) (G : SimpleGraph V)
    (hi : Fintype.card I < Fintype.card V) : algTupleWeight w G Finset.univ = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  apply ite_eq_right
  intro he
  have h : (Finset.univ.image f).card ≤ Fintype.card I :=
    (Finset.card_image_le).trans_eq Finset.card_univ
  rw [he, Finset.card_univ] at h
  exact hi.not_ge h

theorem algTupleLocal (w : SimpleGraph V → (I → V) → ℕ)
    (hw : ∀ (A B : SimpleGraph V) (p : Equiv.Perm V) (f : I → V),
      (∀ i j, A.Adj (f i) (f j) ↔ B.Adj (p (f i)) (p (f j))) →
      w A f = w B (p ∘ f)) :
    LocalWeight (algTupleWeight w) := by
  intro A B p S hp
  refine Fintype.sum_equiv ((Equiv.refl I).arrowCongr p) _ _ ?_
  intro f
  change _ = if Finset.univ.image (p ∘ f) = S.map p.toEmbedding then w B (p ∘ f) else 0
  have he : Finset.univ.image (p ∘ f) = (Finset.univ.image f).map p.toEmbedding := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  simp only [he, Finset.map_inj]
  split
  · rename_i h
    apply hw
    intro i j
    subst S
    exact hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · rfl

theorem algTupleRecovery {G H : SimpleGraph V} (h : SameVDeck G H)
    (hi : Fintype.card I < Fintype.card V)
    (w : SimpleGraph V → (I → V) → ℕ)
    (hw : ∀ (A B : SimpleGraph V) (p : Equiv.Perm V) (f : I → V),
      (∀ i j, A.Adj (f i) (f j) ↔ B.Adj (p (f i)) (p (f j))) →
      w A f = w B (p ∘ f)) :
    (∑ f, w G f) = ∑ f, w H f := by
  rw [← algTupleTotal, ← algTupleTotal]
  exact kellyRecover h _ (algTupleLocal w hw) (algTupleVanish w _ hi) (algTupleVanish w _ hi)

end GraphReconstructionDeckAndAlgebraicSystems
