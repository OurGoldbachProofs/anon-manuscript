import AlgebraicLifting.Core.F64Rigidity
import AlgebraicLifting.Core.CosetSpectrum

namespace AlgebraicLifting.Core.F64
open Finset
open scoped Classical

theorem sharp_character (χ : AddChar (ZMod 3 × ZMod 3) ℂ) (h : χ ≠ 0) :
    ‖Spectrum.coeff (load true) χ‖ = 4 := by
  rw [show load true = _ from funext load_changed]
  simpa using! Spectrum.one_missing 4 0 χ h

theorem sharp_energy : Spectrum.energy (load true) = 128 ∧
    Spectrum.energy (load true) =
      (Fintype.card (Solutions true) : ℝ) * (36 - (Fintype.card (Solutions true) : ℝ)) := by
  have h : Spectrum.energy (load true) = 128 := by
    have eq : Spectrum.energy (load true) =
        ∑ _χ ∈ univ.erase (0 : AddChar (ZMod 3 × ZMod 3) ℂ), (4 : ℝ) ^ 2 :=
      sum_congr rfl fun χ hχ => by rw [sharp_character χ (mem_erase.mp hχ).1]
    rw [eq,sum_const,card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq,
      Fintype.card_prod,ZMod.card]
    norm_num
  exact ⟨h,by rw [h,deficit.1]; norm_num⟩

end AlgebraicLifting.Core.F64
