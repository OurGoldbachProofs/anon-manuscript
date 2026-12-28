module

public import SingmasterPascalAndErdosMoserSystems.SpmEmMoser

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem correction_le {m : ℕ} (hm : 1 < m) : correction m ≤ 6 / (m - 1 : ℚ) := by
  have hmr : (1 : ℚ) < m := by exact_mod_cast hm
  have h2 : (2 : ℚ) / (m + 1 : ℚ) ≤ 2 / (m - 1 : ℚ) := by gcongr; linarith
  have h3 : (2 : ℚ) / (2 * m - 1 : ℚ) ≤ 1 / (m - 1 : ℚ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h4 : (4 : ℚ) / (2 * m + 1 : ℚ) ≤ 2 / (m - 1 : ℚ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  unfold correction
  calc
    _ ≤ 1 / (m - 1 : ℚ) + 2 / (m - 1 : ℚ) + 1 / (m - 1 : ℚ) + 2 / (m - 1 : ℚ) :=
      add_le_add (add_le_add (add_le_add le_rfl h2) h3) h4
    _ = _ := by ring

theorem Solution.coarse {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    5 / 2 < weight (moserPrimes m) := by
  have h11 : (11 : ℚ) ≤ m := by exact_mod_cast h.eleven hm
  have hc : (6 : ℚ) / (m - 1 : ℚ) ≤ 6 / 10 := by gcongr; linarith
  linarith [h.moser hm, correction_le (m := m) (by omega)]

end Spm.Em
