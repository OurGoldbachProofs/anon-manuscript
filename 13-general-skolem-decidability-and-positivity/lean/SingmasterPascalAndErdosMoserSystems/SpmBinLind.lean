module

public import SingmasterPascalAndErdosMoserSystems.SpmBinFibonacci
public import SingmasterPascalAndErdosMoserSystems.SpmBinDiagonal
public import SingmasterPascalAndErdosMoserSystems.SpmBinFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem lind_identity (i : ℕ) :
    (lindRow i - 1).choose (lindColumn i) = (lindRow i).choose (lindColumn i - 1) := by
  have hp : 0 < lindColumn i := Nat.mul_pos (Nat.fib_pos.mpr (by omega))
    (Nat.fib_pos.mpr (by omega))
  have hl : lindColumn i ≤ lindRow i := by rw [lind_sum]; omega
  exact (adjacent_iff hp hl).mpr (lind_quadratic i)

theorem lind_separation {i : ℕ} (hi : 1 ≤ i) : lindRow i < lindValue i := by
  obtain ⟨h,b⟩ := lind_bounds hi
  have c := column_lt (n := lindRow i) (show 1 < lindColumn i - 1 by omega) (by omega)
  rw [Nat.choose_one_right] at c
  rw [lindValue, lind_identity]
  exact c

def sixPoints (n k t : ℕ) : Finset (ℕ × ℕ) :=
  {(n - 1,k), (n - 1,n - 1 - k), (n,k - 1), (n,n - (k - 1)), (t,1), (t,t - 1)}

theorem six_distinct {n k t : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n) (ht : n < t) :
    (sixPoints n k t).card = 6 := by
  unfold sixPoints
  repeat' rw [Finset.card_insert_of_notMem]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finset.card_singleton]
  all_goals omega

theorem six_mem {n k t : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n) (ht : n < t)
    (ha : (n - 1).choose k = t) (hb : n.choose (k - 1) = t) :
    sixPoints n k t ⊆ fiber t := by
  rintro ⟨m,l⟩ h
  rw [mem_fiber (by omega)]
  simp only [sixPoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact ha
  · exact (Nat.choose_symm (by omega)).trans ha
  · exact hb
  · exact (Nat.choose_symm (by omega)).trans hb
  · exact Nat.choose_one_right _
  · exact (Nat.choose_symm (by omega)).trans (Nat.choose_one_right _)

end Spm
