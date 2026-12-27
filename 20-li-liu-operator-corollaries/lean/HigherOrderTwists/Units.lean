import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace UnitsAtS

def dimension (r₁ r₂ s δ : ℕ) := (r₁+r₂-1)+s+δ

theorem right_count (l r₁ r₂ s δ : ℕ) :
    Fintype.card (((Fin (r₁+r₂-1) → Fin l) × (Fin s → Fin l)) ×
      (Fin δ → Fin l)) = l ^ dimension r₁ r₂ s δ := by
  simp [dimension,Nat.pow_add]

theorem square_dimension {r₁ r₂ : ℕ} (s : ℕ) (h : 0 < r₁+r₂) :
    dimension r₁ r₂ s 1 = r₁+r₂+s := by unfold dimension; omega

theorem exact_sequence {r₁ r₂ s δ c m u v : ℕ}
    (dir : u = dimension r₁ r₂ s δ) (sur : m = u+c) (rank : v ≤ m) :
    m-v + v = dimension r₁ r₂ s δ + c := by omega

/-- Generation modulo l implies generation of the entire bounded primary group. -/
theorem primary_generation {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    (l e : ℕ) (bounded : ∀ x : A, (l^e) • x = 0)
    (modulo : ∀ x : A, ∃ y : A, x - l • y ∈ H) : ∀ x : A, x ∈ H := by
  have lift : ∀ k : ℕ, ∀ x : A, ∃ y : A, x - (l^k) • y ∈ H := by
    intro k
    induction k with
    | zero =>
      intro x
      exact ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y,h⟩ := ih x
      obtain ⟨z,hz⟩ := modulo y
      have he := H.add_mem h (H.nsmul_mem hz (l^k))
      rw [smul_sub, sub_add_sub_cancel, ← mul_smul, ← pow_succ] at he
      exact ⟨z,he⟩
  intro x
  obtain ⟨y,h⟩ := lift e x
  simpa only [bounded,sub_zero] using h

theorem one_prime_obstruction {c r : ℕ} (hr : r ≤ 1) (large : 2 ≤ c) :
    1 ≤ c-r := by omega

theorem prime_support {c r t : ℕ} (dep : r+1 ≤ t) :
    c+1-t ≤ c-r := by omega

end UnitsAtS

end HigherOrderTwists
