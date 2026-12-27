import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k] {u : k}

theorem projective_orders :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, nat_card_alternatingGroup]
  simp [Nat.card_eq_fintype_card,Fintype.card_perm,Nat.factorial]

theorem small_cycles (s : Multiset ℕ) (hl : ∀ a ∈ s, 2 ≤ a)
    (hs : s.sum ≤ 5) (he : s.sum = 5 → (-1 : ℤˣ) ^ (s.sum + s.card) = 1) :
    s.lcm ≤ 5 := by
  cases s using Multiset.induction_on with
  | empty => simp
  | cons a s =>
    cases s using Multiset.induction_on with
    | empty => simpa using hs
    | cons b t =>
      cases t using Multiset.induction_on with
      | empty =>
        simp at hl hs he
        have hab : a = 2 ∧ b = 2 ∨ a + b = 5 := by omega
        rcases hab with ⟨rfl,rfl⟩|e
        · simp
        · have hh := he e
          rw [e] at hh
          exact absurd hh (by decide)
      | cons c t =>
        simp at hl hs
        omega

theorem symmetric_four_bound (g : Equiv.Perm (Fin 4)) : orderOf g ≤ 5 := by
  rw [← Equiv.Perm.lcm_cycleType]
  have h := g.sum_cycleType_le
  rw [Fintype.card_fin] at h
  exact small_cycles _ (fun _ => Equiv.Perm.two_le_of_mem_cycleType) (by omega)
    (fun _ => by omega)

theorem alternating_five_bound (g : alternatingGroup (Fin 5)) : orderOf g ≤ 5 := by
  rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType]
  apply small_cycles _ (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
  · simpa using g.val.sum_cycleType_le
  · intro _
    rw [← Equiv.Perm.sign_of_cycleType]
    exact Equiv.Perm.mem_alternatingGroup.mp g.property

end SerreUniformitySiegelAndNonSplitCartan.Cartan
