import MalleConjectureAndStackyTamagawaSystems.MstPermWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*} [Fintype α]

theorem permIndex_one : permIndex (1 : Equiv.Perm α) = 0 := by
  have h : (permIndex (1 : Equiv.Perm α) : ℚ) = 0 := by
    rw [permIndex_sum]
    apply Finset.sum_eq_zero
    intro x _
    have hfix : Function.minimalPeriod (1 : Equiv.Perm α) x = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
    rw [hfix, cycleShare_one]
  exact_mod_cast h

theorem permIndex_pos {g : Equiv.Perm α} (hg : g ≠ 1) :
    0 < permIndex g := by
  obtain ⟨x, hx⟩ : ∃ x : α, g x ≠ x := by
    by_contra! hall
    exact hg (Equiv.Perm.ext hall)
  have hm : Function.minimalPeriod g x ≠ 1 := fun h =>
    hx (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  have hmin : 2 ≤ Function.minimalPeriod g x := by
    have := perm_period_pos g x
    omega
  have hq : (0 : ℚ) < permIndex g := by
    rw [permIndex_sum]
    apply Finset.sum_pos' (fun i _ => cycleShare_nonneg (perm_period_pos g i))
    exact ⟨x, Finset.mem_univ _, lt_of_lt_of_le (by norm_num [cycleShare])
      (cycleShare_mono (by decide) hmin)⟩
  exact_mod_cast hq

theorem permIndex_eq_zero_iff (g : Equiv.Perm α) : permIndex g = 0 ↔ g = 1 := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => (permIndex_pos hn).ne' h
  · rintro rfl
    exact permIndex_one

theorem permIndex_pos_iff (g : Equiv.Perm α) : 0 < permIndex g ↔ g ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, permIndex_eq_zero_iff]

end MalleConjectureAndStackyTamagawaSystems
