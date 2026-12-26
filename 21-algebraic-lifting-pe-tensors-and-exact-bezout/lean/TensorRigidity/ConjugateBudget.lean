import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.Lattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.ConjugateBudget

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem independent_intersections (A B C : Submodule K V)
    (ht : ∀ v, v ∈ A → v ∈ B → v ∈ C → v = 0)
    {x y z : V} (hx : x ∈ B ⊓ C) (hy : y ∈ A ⊓ C) (hz : z ∈ A ⊓ B)
    (hs : x + y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx' : x = 0 := by
    apply ht _ _ hx.1 hx.2
    rw [add_assoc] at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    exact A.neg_mem (A.add_mem hy.1 hz.1)
  rw [hx', zero_add] at hs
  have hy' : y = 0 := by
    apply ht _ hy.1 _ hy.2
    rw [eq_neg_of_add_eq_zero_left hs]
    exact B.neg_mem hz.2
  rw [hy', zero_add] at hs
  exact ⟨hx',hy',hs⟩

def spare (n : ℕ) : ℕ := n * ((n-1)*(n-2) + 6)
def pairCost (n : ℕ) : ℕ := 3*n*(n-1)

theorem positive_difference (n : ℕ) (hn : 6 ≤ n) :
    n*(n*(n-1)) + (n-3)*pairCost n ≤ (n-3)*spare n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold spare pairCost
  rw [show 6+k-1 = 5+k by omega, show 6+k-2 = 4+k by omega,
      show 6+k-3 = 3+k by omega]
  have h : (3+k)*((6+k)*((5+k)*(4+k)+6)) =
      (6+k)*((6+k)*(5+k)) + (3+k)*(3*(6+k)*(5+k)) +
      (6+k)*(3+18*k+8*k^2+k^3) := by ring
  rw [h]
  exact Nat.le_add_right _ _

theorem packing (n s : ℕ) (hn : 6 ≤ n)
    (hc : 3*(n-3)*s ≤ n*(n*(n-1)/2)) :
    6*s + pairCost n ≤ spare n := by
  have h1 : 2*(n*(n-1)/2) ≤ n*(n-1) := by omega
  have h2 := Nat.mul_le_mul_left n h1
  have h3 : (n-3)*(6*s) ≤ n*(n*(n-1)) := by
    calc
      _ = 2*(3*(n-3)*s) := by ring
      _ ≤ 2*(n*(n*(n-1)/2)) := Nat.mul_le_mul_left _ hc
      _ = n*(2*(n*(n-1)/2)) := by ring
      _ ≤ _ := h2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n-3 by omega)
  rw [Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add_right h3 _) (positive_difference n hn)

theorem projective_total (n s hits : ℕ) (hn : 6 ≤ n)
    (hc : 3*(n-3)*s ≤ n*(n*(n-1)/2))
    (hz : 6*hits ≤ 3*((n+1)*n*(n-1)) + 6*s) :
    6*hits ≤ 4*n*(n-1)*(n-2)+6*n*(n-1)+6*n := by
  have hh := packing n s hn hc
  unfold pairCost spare at hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 6+k-1 = 5+k by omega, show 6+k-2 = 4+k by omega] at hh ⊢
  rw [show 6+k-1 = 5+k by omega] at hz
  have h : 4*(6+k)*(5+k)*(4+k)+6*(6+k)*(5+k)+6*(6+k)+3*(6+k)*(5+k) =
      3*((6+k+1)*(6+k)*(5+k)) + (6+k)*((5+k)*(4+k)+6) := by ring
  apply Nat.le_of_add_le_add_right (b := 3*(6+k)*(5+k))
  rw [h]
  exact Nat.le_trans (Nat.add_le_add_right hz _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hh _)

end TensorRigidity.ConjugateBudget
