import CentralSimpleAlgebrasAndCubics.WindowTables
import CentralSimpleAlgebrasAndCubics.HilbertSymbol

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Window


open Hilbert

def bit (t : ℤ) : ZMod 2 := if t = 1 then 0 else 1

theorem bit_product (s : Finset ℕ) (x y : ℚˣ) :
    (∏ v ∈ s, symbol v x y) = 1 ∧ (∑ v ∈ s, bit (symbol v x y)) = 0 ∨
    (∏ v ∈ s, symbol v x y) = -1 ∧ (∑ v ∈ s, bit (symbol v x y)) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ih with ⟨hp,hs⟩ | ⟨hp,hs⟩ <;> rw [hp,hs] <;>
      rcases symbol_sign v x y with h' | h' <;> simp [h', bit, h]

def quaternionInvariants (x y : ℚˣ) : Local :=
  ∑ p ∈ places x ∪ places y, Finsupp.single p (fraction 2 (bit (symbol p x y)))

theorem quaternion_at (x y : ℚˣ) (p : ℕ) :
    quaternionInvariants x y p = if symbol p x y = 1 then 0 else ↑(1 / 2 : ℚ) := by
  by_cases hp : p ∈ places x ∪ places y
  · rw [quaternionInvariants, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem p hp (by intro q _ hq; simp [hq]), Finsupp.single_eq_same]
    unfold bit
    split
    · exact map_zero _
    · rw [fraction_val, show (1 : ZMod 2).val = 1 by decide]
      norm_num
  · rw [outside x y p hp]
    simp only [quaternionInvariants, Finsupp.coe_finsetSum, Finset.sum_apply, ↓reduceIte]
    exact Finset.sum_eq_zero (fun q hq => Finsupp.single_eq_of_ne (by grind))

theorem quaternion_sum_zero (x y : ℚˣ) : total (quaternionInvariants x y) = 0 := by
  have h := bit_product (places x ∪ places y) x y
  rw [reciprocity_union] at h
  have hz : ∑ p ∈ places x ∪ places y, bit (symbol p x y) = 0 := by simpa using h
  unfold total quaternionInvariants
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index (h := fun _ u => u) rfl, ← map_sum, hz, map_zero]

theorem quaternion_single_place_impossible (x y : ℚˣ) (p : ℕ) :
    ¬ (symbol p x y = -1 ∧ ∀ q, q ≠ p → symbol q x y = 1) := by
  rintro ⟨hp,hq⟩
  have h := reciprocity x y (insert p (places x ∪ places y))
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  rw [Finset.prod_eq_single_of_mem p (Finset.mem_insert_self _ _) (fun q _ => hq q),hp] at h
  norm_num at h

end Window
end CentralSimpleAlgebrasAndCubics
end
