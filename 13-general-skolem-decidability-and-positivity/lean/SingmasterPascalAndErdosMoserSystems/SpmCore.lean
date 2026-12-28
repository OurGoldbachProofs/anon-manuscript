module

public import SingmasterPascalAndErdosMoserSystems.SpmBinRecord
public import SingmasterPascalAndErdosMoserSystems.SpmBinLogBound
public import SingmasterPascalAndErdosMoserSystems.SpmEmConclusions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem double_header :
    N 3003 = 8 ∧
    (∀ t : ℕ, 1 < t → Nat.log 2 (Nat.log 2 t) * N t ≤ 23 * Nat.log 2 t) ∧
    (∀ m k : ℕ, Em.Solution m k → 3 < m →
      10^41 < m ∧ 120 ∣ k ∧ Real.log 2 - 2 / (m : ℝ) ≤ (k : ℝ) / m ∧
        (k : ℝ) / m < Real.log 2) :=
  ⟨record_multiplicity, fun _ ht => N_log_log ht,
    fun _ _ h hm => ⟨h.lower hm, h.one_twenty hm, h.growth⟩⟩

end Spm
