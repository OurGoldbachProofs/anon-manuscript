import MalleConjectureAndStackyTamagawaSystems.MstPermOrbits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*} [Fintype α]

theorem permOrbitCount_sum (g : Equiv.Perm α) :
    (permOrbitCount g : ℚ) = ∑ x, (Function.minimalPeriod g x : ℚ)⁻¹ := by
  classical
  let q := Quotient.mk (Equiv.Perm.SameCycle.setoid g)
  rw [← Fintype.sum_fiberwise q (fun x => (Function.minimalPeriod g x : ℚ)⁻¹)]
  calc
    _ = ∑ _ : Quotient (Equiv.Perm.SameCycle.setoid g), (1 : ℚ) := by
      simp [permOrbitCount, Nat.card_eq_fintype_card]
    _ = _ := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
      symm
      calc
        _ = ∑ _ : {y : α // q y = q x}, (Function.minimalPeriod g x : ℚ)⁻¹ := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [perm_period_same g (show g.SameCycle x y.val from Quotient.exact y.property.symm)]
        _ = 1 := by
          have hc : Fintype.card {y : α // q y = q x} = Function.minimalPeriod g x :=
            (Fintype.card_congr (permOrbitEquiv g x)).symm.trans (Fintype.card_fin _)
          have hn : (Function.minimalPeriod g x : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (perm_period_pos g x).ne'
          rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_inv_cancel₀ hn]

/-- Each point pays its share of the index of its cycle. -/
noncomputable def cycleShare (n : ℕ) : ℚ := 1 - (n : ℚ)⁻¹

theorem permIndex_sum (g : Equiv.Perm α) :
    (permIndex g : ℚ) = ∑ x, cycleShare (Function.minimalPeriod g x) := by
  rw [permIndex, Nat.cast_sub (permOrbitCount_le g), permOrbitCount_sum]
  simp [cycleShare, Finset.sum_sub_distrib]

theorem cycleShare_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    cycleShare m ≤ cycleShare n := by
  unfold cycleShare
  rw [← one_div, ← one_div]
  exact sub_le_sub_left (one_div_le_one_div_of_le
    (by exact_mod_cast hm) (by exact_mod_cast hmn)) _

theorem cycleShare_one : cycleShare 1 = 0 := by simp [cycleShare]

theorem cycleShare_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ cycleShare m := by
  rw [← cycleShare_one]
  exact cycleShare_mono (by decide) hm

end MalleConjectureAndStackyTamagawaSystems
