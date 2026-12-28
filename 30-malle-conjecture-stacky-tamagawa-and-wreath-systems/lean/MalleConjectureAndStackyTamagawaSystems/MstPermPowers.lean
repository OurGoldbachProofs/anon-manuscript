import MalleConjectureAndStackyTamagawaSystems.MstPermWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*} [Fintype α]

theorem perm_period_pow (g : Equiv.Perm α) (k : ℕ) (x : α) :
    Function.minimalPeriod (g ^ k) x =
      Function.minimalPeriod g x / Nat.gcd (Function.minimalPeriod g x) k := by
  rw [Equiv.Perm.coe_pow]
  exact Function.minimalPeriod_iterate_eq_div_gcd'
    (Function.minimalPeriod_pos_iff_mem_periodicPts.mp (perm_period_pos g x))

theorem permIndex_pow_le (g : Equiv.Perm α) (k : ℕ) :
    permIndex (g ^ k) ≤ permIndex g := by
  have h : (permIndex (g ^ k) : ℚ) ≤ permIndex g := by
    rw [permIndex_sum, permIndex_sum]
    apply Finset.sum_le_sum
    intro x _
    apply cycleShare_mono (perm_period_pos _ _)
    rw [perm_period_pow]
    exact Nat.div_le_self _ _
  exact_mod_cast h

theorem permIndex_pow_coprime (g : Equiv.Perm α) {k : ℕ}
    (hk : Nat.Coprime k (orderOf g)) : permIndex (g ^ k) = permIndex g := by
  apply Nat.cast_injective (R := ℚ)
  rw [permIndex_sum, permIndex_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [perm_period_pow, (Nat.Coprime.of_dvd_left (perm_period_dvd g x) hk.symm).gcd_eq_one,
    Nat.div_one]

end MalleConjectureAndStackyTamagawaSystems
