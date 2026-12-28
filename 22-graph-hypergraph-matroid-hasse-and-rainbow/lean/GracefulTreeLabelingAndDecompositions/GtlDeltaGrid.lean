import GracefulTreeLabelingAndDecompositions.GtlDeltaArithmetic
import GracefulTreeLabelingAndDecompositions.GtlBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

def row (m : ℕ) (i : ℕ) (b : Fin 2) := if b = 0 then i else m-i

def grid (m n : ℕ) (c : W → Fin 2) (g : W → ℕ) (i : ℕ) (y : W) :=
  row m i (c y)*(n+1)+g y

theorem row_le {i : ℕ} (e : i ≤ m) (b : Fin 2) : row m i b ≤ m := by
  unfold row
  split <;> omega

theorem row_eq {i j : ℕ} (e : i ≤ m) (l : j ≤ m) {b : Fin 2}
    (h : row m i b = row m j b) : i = j := by
  unfold row at h
  split at h <;> omega

theorem grid_bound (a : IsGraceful H n g) {i : ℕ} (e : i ≤ m) (c : W → Fin 2) (x : W) :
    grid m n c g i x < (m+1)*(n+1) := by
  have t := Nat.mul_le_mul_right (n+1) (row_le e (c x))
  have := a.bound x
  unfold grid
  rw [Nat.succ_mul m]
  omega

theorem grid_inj (a : IsGraceful H n g) {i j : ℕ} (e : i ≤ m) (l : j ≤ m)
    {x y : W} (h : grid m n c g i x = grid m n c g j y) : i = j ∧ x = y := by
  obtain ⟨r,s⟩ := row_injective (Nat.lt_succ_of_le (a.bound x))
    (Nat.lt_succ_of_le (a.bound y)) h
  have t := a.inj s
  subst y
  exact ⟨row_eq e l r,rfl⟩

theorem grid_shift (c : W → Fin 2) (g : W → ℕ) {i j : ℕ} (e : i ≤ m) (l : j ≤ m)
    (x : W) : gap (grid m n c g i x) (grid m n c g j x) = gap i j * (n+1) := by
  have r : gap (row m i (c x)) (row m j (c x)) = gap i j := by
    unfold row gap
    split <;> omega
  rw [← r]
  unfold grid gap
  rw [Nat.add_sub_add_right,Nat.add_sub_add_right,Nat.add_mul,Nat.sub_mul,Nat.sub_mul]

end GracefulTreeLabelingAndDecompositions
