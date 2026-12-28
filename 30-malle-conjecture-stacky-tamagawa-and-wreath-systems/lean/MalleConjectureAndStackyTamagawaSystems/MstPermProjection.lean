import MalleConjectureAndStackyTamagawaSystems.MstPermWreath
import MalleConjectureAndStackyTamagawaSystems.MstPermDetection
import MalleConjectureAndStackyTamagawaSystems.MstPermProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
/-- The orbit upstairs maps onto the orbit of the block. -/
theorem block_period_dvd (f : β → Equiv.Perm α) (h : Equiv.Perm β) (p : β × α) :
    Function.minimalPeriod h p.1 ∣ Function.minimalPeriod (blockPerm f h) p :=
  perm_period_map_dvd (f := Prod.fst) (fun _ => rfl) p

theorem blockPerm_quotient_bound (f : β → Equiv.Perm α) (h : Equiv.Perm β) :
    Fintype.card α * permIndex h ≤ permIndex (blockPerm f h) := by
  have hq : ((Fintype.card α * permIndex h : ℕ) : ℚ) ≤ permIndex (blockPerm f h) := by
    rw [Nat.cast_mul, permIndex_sum, permIndex_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ => cycleShare_mono (perm_period_pos _ _)
      (Nat.le_of_dvd (perm_period_pos _ _) (block_period_dvd f h (y, x)))
  exact_mod_cast hq

theorem blockPerm_moved_block (f : β → Equiv.Perm α) {h : Equiv.Perm β} (hh : h ≠ 1) :
    Fintype.card α ≤ permIndex (blockPerm f h) :=
  (Nat.le_mul_of_pos_right _ (permIndex_pos hh)).trans (blockPerm_quotient_bound f h)

theorem permIndex_prod_lower_left (g : Equiv.Perm α) (h : Equiv.Perm β) :
    Fintype.card β * permIndex g ≤ permIndex (Equiv.prodCongr g h) :=
  blockPerm_quotient_bound (fun _ => h) g

theorem permIndex_prod_lower_right (g : Equiv.Perm α) (h : Equiv.Perm β) :
    Fintype.card α * permIndex h ≤ permIndex (Equiv.prodCongr g h) := by
  rw [permIndex_prod_swap]
  exact permIndex_prod_lower_left _ _

end MalleConjectureAndStackyTamagawaSystems
