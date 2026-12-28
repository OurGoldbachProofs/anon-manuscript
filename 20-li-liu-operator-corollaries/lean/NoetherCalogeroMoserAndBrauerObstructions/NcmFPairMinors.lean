import NoetherCalogeroMoserAndBrauerObstructions.NcmFBerlekamp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm Finset Matrix

variable {n : ℕ}

def lowerPairSet (a : Σ _ : Fin n, Fin n) : Finset (Fin n) := {a.2, a.1}

theorem lowerPairSet_bij :
    Set.BijOn (@lowerPairSet n) (finPairsLT n : Set (Σ _ : Fin n, Fin n))
      (((univ : Finset (Fin n)).powersetCard 2) : Set (Finset (Fin n))) := by
  refine ⟨fun a ha => mem_powersetCard.mpr
    ⟨subset_univ _, card_pair (mem_finPairsLT.mp ha).ne⟩, ?_, ?_⟩
  · rintro ⟨i, j⟩ h ⟨k, l⟩ h' he
    have hji : j < i := mem_finPairsLT.mp h
    have hlk : l < k := mem_finPairsLT.mp h'
    change ({j, i} : Finset (Fin n)) = {l, k} at he
    have hi : i ∈ ({l, k} : Finset (Fin n)) := by rw [← he]; simp
    have hj : j ∈ ({l, k} : Finset (Fin n)) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | omega
  · intro s hs
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    rcases hij.lt_or_gt with h | h
    · exact ⟨⟨j, i⟩, mem_finPairsLT.mpr h, rfl⟩
    · exact ⟨⟨i, j⟩, mem_finPairsLT.mpr h, pair_comm _ _⟩

def orderedPairEquiv (i j : Fin n) (h : i ≠ j) : Fin 2 ≃ ↥({i, j} : Finset (Fin n)) :=
  Equiv.ofBijective
    (fun t => if t = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩)
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_, by rw [Fintype.card_fin, Fintype.card_coe, card_pair h]⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Subtype.ext_iff, h, h.symm])

theorem principal_pair_det {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) (h : i ≠ j) :
    (M.submatrix (Subtype.val : ↥({i,j} : Finset (Fin n)) → Fin n) Subtype.val).det =
      M i i * M j j - M i j * M j i := by
  rw [← det_submatrix_equiv_self (orderedPairEquiv i j h), det_fin_two]
  rfl

end

end NoetherCalogeroMoserAndBrauerObstructions
