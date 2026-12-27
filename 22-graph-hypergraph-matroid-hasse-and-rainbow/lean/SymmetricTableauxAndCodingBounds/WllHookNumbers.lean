module

public import SymmetricTableauxAndCodingBounds.SymContent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Tableau Finset
variable {k n : ℕ}

def padded (a : Fin k → ℕ) (i : ℕ) := if h : i < k then a ⟨i,h⟩ else 0

lemma pad_valid {a : Fin k → ℕ} (h : Antitone a) : Valid (padded a) := by
  refine ⟨fun i j hij => ?_,k,?_⟩
  · unfold padded
    split_ifs with v u
    · exact h (show (⟨i,u⟩ : Fin k) ≤ ⟨j,v⟩ from hij)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  · simp [padded]

def Example (n : ℕ) (a : Fin k → ℕ) (p v : ℕ) :=
  ∃ b : Diagram n, b.val = padded a ∧ product (chart b.property.1) = p ∧ f b = v

lemma certify (a : Fin k → ℕ) (p v : ℕ)
    (ha : ∀ i j : Fin k, i ≤ j → a j ≤ a i) (hs : ∑ i, a i = n)
    (hp : (∏ i, ∏ j ∈ range (a i), Lattice.hook a i j) = p) (hv : v*p = n.factorial) :
    Example n a p v := by
  have h := pad_valid (a := a) (fun i j => ha i j)
  have z : padded a k = 0 := by simp [padded]
  have e : size (padded a) = n := by
    rw [h.size_eq z, ← Fin.sum_univ_eq_sum_range]
    simpa [padded] using hs
  let b : Diagram n := ⟨padded a,h,e⟩
  let D := chart h
  have dz : D.rowLen k = 0 := by rw [show D.rowLen = _ from chart_rows h, z]
  have H : padRows D k = a := by
    funext i
    simp [padRows,D,chart_rows,padded]
  have E : product D = p := by
    apply Nat.cast_injective (R := ℚ)
    rw [product,Nat.cast_prod,← cells_product dz,← hp,Nat.cast_prod]
    change (∏ i : Fin k, ∏ j ∈ range (padRows D k i), (hook D (i.val,j) : ℚ)) = _
    conv_rhs => rw [← H]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_prod]
    exact prod_congr rfl fun j hj => congrArg Nat.cast (pad_hook dz i (mem_range.mp hj)).symm
  refine ⟨b, rfl, E, ?_⟩
  have F := hook_length b
  change f b * product D = _ at F
  apply Nat.eq_of_mul_eq_mul_right (hook_pos D)
  rw [F, E, hv]

theorem hooks_three :
    Example 3 ![3] 6 1 ∧ Example 3 ![2,1] 3 2 ∧ Example 3 ![1,1,1] 6 1 := by
  repeat' first | apply And.intro | apply certify | decide +kernel

theorem hooks_four :
    Example 4 ![4] 24 1 ∧ Example 4 ![3,1] 8 3 ∧ Example 4 ![2,2] 12 2 ∧
    Example 4 ![2,1,1] 8 3 ∧ Example 4 ![1,1,1,1] 24 1 := by
  repeat' first | apply And.intro | apply certify | decide +kernel

theorem hooks_five :
    Example 5 ![5] 120 1 ∧ Example 5 ![4,1] 30 4 ∧ Example 5 ![3,2] 24 5 ∧
    Example 5 ![3,1,1] 20 6 ∧ Example 5 ![2,2,1] 24 5 ∧ Example 5 ![2,1,1,1] 30 4 ∧
    Example 5 ![1,1,1,1,1] 120 1 := by
  repeat' first | apply And.intro | apply certify | decide +kernel

end SymmetricTableauxAndCodingBounds.Hooks
