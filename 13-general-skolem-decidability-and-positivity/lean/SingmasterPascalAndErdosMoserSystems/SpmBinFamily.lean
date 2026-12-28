module

public import SingmasterPascalAndErdosMoserSystems.SpmBinLind
public import SingmasterPascalAndErdosMoserSystems.SpmBinRecord

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Six concrete coordinates, including both reflections and the first column. -/
theorem lind_witness {i : ℕ} (hi : 1 ≤ i) :
    (sixPoints (lindRow i) (lindColumn i) (lindValue i)).card = 6 ∧
    sixPoints (lindRow i) (lindColumn i) (lindValue i) ⊆ fiber (lindValue i) := by
  obtain ⟨a,b⟩ := lind_bounds hi
  have c := lind_separation hi
  exact ⟨six_distinct (by omega) (by omega) c,
    six_mem (by omega) (by omega) c rfl (lind_identity i).symm⟩

theorem lind_multiplicity {i : ℕ} (hi : 1 ≤ i) : 6 ≤ N (lindValue i) := by
  obtain ⟨h,s⟩ := lind_witness hi
  exact h ▸ Finset.card_le_card s

theorem lind_first_record : lindValue 1 = 3003 := by
  rw [lindValue, show lindRow 1 = 15 by decide, show lindColumn 1 = 6 by decide]
  exact record_sextic

theorem lind_unbounded (bound : ℕ) : ∃ t, bound < t ∧ 6 ≤ N t := by
  let i := bound + 1
  have hi : 1 ≤ i := by unfold i; omega
  have h : bound < Nat.fib (2 * i + 3) :=
    lt_of_lt_of_le (by unfold i; omega) (Nat.le_fib_self (by omega))
  have r : bound < lindRow i := lt_of_lt_of_le h
    (Nat.le_mul_of_pos_left _ (Nat.fib_pos.mpr (by omega)))
  exact ⟨lindValue i, r.trans (lind_separation hi), lind_multiplicity hi⟩

end Spm
