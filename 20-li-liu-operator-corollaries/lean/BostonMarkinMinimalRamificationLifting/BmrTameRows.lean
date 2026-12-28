import BostonMarkinMinimalRamificationLifting.BmrJetEvaluation
import BostonMarkinMinimalRamificationLifting.BmrSlopeEvaluation
import BostonMarkinMinimalRamificationLifting.BmrExtraRow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c m d : ℕ}

theorem first_row (F : FrobeniusSystem d) (h : HigherMasseyRealization F)
    (hχ : CyclotomicFrobenius F) :
    let y := F (model c m d) (inertia c m) none
    let x := inertia c m (d := d) none
    y * x * y⁻¹ = x^113 := by
  obtain ⟨hy,hw,hz⟩ := jet_symbols (c := c) (m := m) F h
  apply diagonal_ext <;> rw [map_mul, map_mul, map_inv, map_pow]
  · exact jet_relation _ hy hw hz
  · apply (rotor_koch _ _).mpr
    simpa only [Nat.cast_ofNat, slope] using slope_frob (c := c) (m := m) F hχ
  · exact mark_fixed _ (tame_mark _ (by simp)) _ 113 (by decide)

theorem all_tame_rows {s : Index d → ℕ} (hs : GoodSupport s)
    (F : FrobeniusSystem d) (h : HigherMasseyRealization F) (hχ : CyclotomicFrobenius F)
    (i : Index d) (hi : i ≠ some none) :
    let y := F (model c m d) (inertia c m) i
    y * inertia c m i * y⁻¹ = inertia c m i ^ s i := by
  rcases i with _|(_|j)
  · rw [hs.2.1]
    exact first_row F h hχ
  · exact (hi rfl).elim
  · exact extra_row j _ _ (hs.2.2.2 j).2

end BostonMarkinMinimalRamificationLifting

end
