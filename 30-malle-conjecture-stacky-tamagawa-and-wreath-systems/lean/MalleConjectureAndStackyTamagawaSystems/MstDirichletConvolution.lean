import Mathlib.NumberTheory.LSeries.Convolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

noncomputable def abscissa (f : ℕ → ℂ) := LSeries.abscissaOfAbsConv f

theorem convolutionBound {f g : ℕ → ℂ} {a : EReal}
    (hf : abscissa f ≤ a) (hg : abscissa g ≤ a) :
    abscissa (LSeries.convolution f g) ≤ a :=
  (LSeries.abscissaOfAbsConv_convolution_le f g).trans (max_le hf hg)

theorem tripleConvolution {f g h : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) (hh : LSeriesSummable h s) :
    LSeriesSummable (LSeries.convolution (LSeries.convolution f g) h) s ∧
    LSeries (LSeries.convolution (LSeries.convolution f g) h) s =
      LSeries f s * LSeries g s * LSeries h s := by
  exact ⟨(hf.convolution hg).convolution hh, by
    rw [LSeries_convolution' (hf.convolution hg) hh,LSeries_convolution' hf hg]⟩

end MalleConjectureAndStackyTamagawaSystems
