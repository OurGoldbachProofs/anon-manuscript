module

public import SingmasterPascalAndErdosMoserSystems.SpmBinDescent
public import SingmasterPascalAndErdosMoserSystems.SpmBinLind

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem diagonal_parameter {a k : ℕ} (hk : 0 < k) (h : a * (a + 1) = (a + k) * k) :
    ∃ i, a = Nat.fib (2 * i + 2) ^ 2 ∧ k = lindColumn i := by
  induction a using Nat.strong_induction_on generalizing k with
  | ind a ih =>
    by_cases ha : 1 < a
    · obtain ⟨u,v,lt,pos,eq,hu,hv⟩ := diagonal_descent ha h
      obtain ⟨i,rfl,rfl⟩ := ih u lt pos eq
      exact ⟨i + 1, hu.trans (lind_step i).1.symm, hv.trans (lind_step i).2.symm⟩
    · have a1 : a = 1 := by
        by_contra ne
        have a0 : a = 0 := by omega
        rw [a0, zero_mul, zero_add] at h
        exact (Nat.mul_pos hk hk).ne h
      have k1 : k = 1 := by
        by_contra ne
        nlinarith only [a1, h, show 2 ≤ k by omega, show 1 ≤ a by omega]
      subst a k
      exact ⟨0, by decide, by decide⟩

theorem lindColumn_strict : StrictMono lindColumn := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [(lind_step i).2]
  omega

/-- The Fibonacci parametrisation exhausts all adjacent collisions of this
orientation, including the unit entry at index zero. -/
theorem adjacent_classification {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (n - 1).choose k = n.choose (k - 1) ↔
    ∃! i, n = lindRow i ∧ k = lindColumn i := by
  constructor
  · intro h
    have e := (adjacent_iff hk hn).mp h
    have en : n - k + k = n := Nat.sub_add_cancel hn
    obtain ⟨i, u, v⟩ := diagonal_parameter (a := n - k) hk (by rw [en]; exact e)
    exact ⟨i, ⟨by rw [lind_sum]; omega, v⟩,
      fun _ p => lindColumn_strict.injective (p.2.symm.trans v)⟩
  · rintro ⟨i, ⟨rfl,rfl⟩, _⟩
    exact lind_identity i

/-- Successive values are distinct even before passing to the subsequence
of indices at least one. -/
theorem lindValue_strict : StrictMono lindValue := by
  apply strictMono_nat_of_lt_succ
  intro i
  have s := lindColumn_strict (show i < i + 1 by omega)
  have r : lindRow i ≤ lindRow (i + 1) := by
    rw [lind_sum i, lind_sum (i + 1), (lind_step i).1]
    omega
  have b := (lind_bounds (show 1 ≤ i + 1 by omega)).2
  exact lt_of_le_of_lt (Nat.choose_le_choose _ (Nat.sub_le_sub_right r 1))
    (column_lt s (by omega))

end Spm
