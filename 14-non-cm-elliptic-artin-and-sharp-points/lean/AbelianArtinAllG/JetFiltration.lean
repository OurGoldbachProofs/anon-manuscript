import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.JetFiltration

/-- A surviving determinant term. Each entry has an integral order.
A slot with order j pays for every layer below j. -/
def layers (L : ℕ) (orders : List ℕ) :=
  (List.range L).map fun j => (orders.filter fun u => decide (j < u)).length

theorem count_layers (L : ℕ) (orders : List ℕ) :
    (layers L orders).sum ≤ orders.sum := by
  have aux (k : ℕ) (v : List ℕ) :
        (layers k v).sum + (v.map (fun x => x-k)).sum = v.sum := by
      induction k with
      | zero => simp [layers]
      | succ k h =>
        have step : (v.filter (fun u => decide (k < u))).length +
            (v.map (fun x => x-(k+1))).sum = (v.map (fun x => x-k)).sum := by
          clear h
          induction v with
          | nil => simp
          | cons a t ht =>
            by_cases ha : k < a
            · simp [List.filter, ha]; omega
            · simp [List.filter, ha]; omega
        simp only [layers, List.range_succ, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        unfold layers at h
        omega
  have hh := aux L orders
  omega

def rent (m : ℕ) (slots : ℕ → ℕ) (n L : ℕ) :=
  ((List.range L).map fun i => n - m * slots (i+1)).sum

theorem local_charge (orders : List ℕ) (m : ℕ) (slots : ℕ → ℕ)
    (cap : ∀ j : ℕ, (orders.filter (fun u => decide (u ≤ j))).length ≤ m*slots (j+1))
    (L : ℕ) : rent m slots orders.length L ≤ orders.sum := by
  apply Nat.le_trans _ (count_layers L orders)
  unfold rent layers
  induction L with
  | zero => simp
  | succ i h =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    apply Nat.add_le_add h
    have split (v : List ℕ) : v.length = (v.filter (fun u => decide (u ≤ i))).length +
        (v.filter (fun u => decide (i < u))).length := by
      induction v with
      | nil => simp
      | cons a t ht =>
        rcases Nat.lt_or_ge i a with h1|h1
        · simp [List.filter, h1, Nat.not_le.mpr h1]; omega
        · simp [List.filter, h1, Nat.not_lt.mpr h1]; omega
    have := cap i
    have := split orders
    omega

theorem slots_recurrence (g j : ℕ) :
    (j+g+1).choose (g+1) = (j+g).choose g + (j+g).choose (g+1) :=
  Nat.choose_succ_succ _ _

theorem growth (g j : ℕ) :
    j^g ≤ (Nat.factorial g) * (j+g-1).choose g := by
  cases j with
  | zero =>
    cases g with
    | zero => decide
    | succ g => simp
  | succ j =>
    rw [show j+1+g-1=j+g by omega, ← Nat.descFactorial_eq_factorial_mul_choose]
    induction g with
    | zero => simp
    | succ g h =>
      rw [← Nat.add_assoc, Nat.succ_descFactorial_succ, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) h

end AbelianArtinAllG.JetFiltration

#print axioms AbelianArtinAllG.JetFiltration.count_layers
#print axioms AbelianArtinAllG.JetFiltration.local_charge
#print axioms AbelianArtinAllG.JetFiltration.slots_recurrence
#print axioms AbelianArtinAllG.JetFiltration.growth
