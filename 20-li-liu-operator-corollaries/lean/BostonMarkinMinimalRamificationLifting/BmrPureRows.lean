import BostonMarkinMinimalRamificationLifting.BmrBinaryWitness
import BostonMarkinMinimalRamificationLifting.BmrExtraRow
import BostonMarkinMinimalRamificationLifting.BmrGeneration
import BostonMarkinMinimalRamificationLifting.BmrLocalRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem model_free_rows {c : ℕ} (hc : 3 ≤ c) (m d : ℕ) (s : Places d → ℕ)
    (hs : s none = 113) (he : ∀ i, s (some (some i)) % 8 = 1) :
    freeRows (model c m d) s {i | i ≠ some none} := by
  obtain ⟨y,hy⟩ := pure_pair hc m d
  refine ⟨inertia c m,fun _ => y,model_generates c m d,?_⟩
  rintro (_|(_|i)) hi
  · rw [hs]
    exact hy
  · exact (hi rfl).elim
  · exact extra_row i y _ (he i)

end BostonMarkinMinimalRamificationLifting

end
