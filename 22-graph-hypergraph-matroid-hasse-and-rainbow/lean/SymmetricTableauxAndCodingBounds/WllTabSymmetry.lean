module
public import SymmetricTableauxAndCodingBounds.TabSchensted

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

def allPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  ⟨permsOfList (List.finRange n),nodup_permsOfList (List.nodup_finRange n)⟩

lemma allPerms_univ (n : ℕ) : allPerms n = univ := by
  apply eq_univ_of_forall
  intro σ
  change σ ∈ permsOfList (List.finRange n)
  apply mem_permsOfList_of_mem
  simp

def involutions (n : ℕ) :=
  (allPerms n).filter fun σ => ∀ i, σ (σ i) = i

theorem count_involutions (n : ℕ) : ∑ b : Diagram n, f b = (involutions n).card := by
  rw [involution_count,Fintype.card_subtype,involutions,allPerms_univ]
  apply congrArg Finset.card
  apply filter_congr
  intro σ _
  rw [pow_two]
  exact ⟨fun h i => DFunLike.congr_fun h i, fun h => Equiv.ext h⟩

def cycleThree : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

def transposition : Equiv.Perm (Fin 3) := Equiv.swap 0 2

theorem cycle_separates : cycleThree ^ 2 ≠ 1 ∧ P cycleThree ≠ Q cycleThree := by
  have h : cycleThree ^ 2 ≠ 1 := by
    intro he
    have h0 := DFunLike.congr_fun he 0
    exact (by decide : (cycleThree ^ 2) 0 ≠ (1 : Equiv.Perm (Fin 3)) 0) h0
  exact ⟨h,fun e => h ((is_involution_iff_P_eq_Q _).mpr e)⟩

theorem transposition_agrees : transposition = transposition⁻¹ ∧
    P transposition = Q transposition := by
  have h : transposition = transposition⁻¹ := by simp [transposition]
  exact ⟨h,(is_involution_iff_P_eq_Q _).mp (by rw [pow_two, mul_eq_one_iff_eq_inv]; exact h)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem small_involution_counts :
    (∑ b : Diagram 0, f b) = 1 ∧ (∑ b : Diagram 1, f b) = 1 ∧
    (∑ b : Diagram 2, f b) = 2 ∧ (∑ b : Diagram 3, f b) = 4 ∧
    (∑ b : Diagram 4, f b) = 10 ∧ (∑ b : Diagram 5, f b) = 26 := by
  simp only [count_involutions]
  decide +kernel

end SymmetricTableauxAndCodingBounds.Tableau
