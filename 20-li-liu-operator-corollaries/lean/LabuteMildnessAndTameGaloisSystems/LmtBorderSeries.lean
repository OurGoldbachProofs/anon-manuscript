import LabuteMildnessAndTameGaloisSystems.LmtBorderPolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

def uniformizerSeries (F : Type) [Field F] : LaurentSeries F := HahnSeries.single 1 1

theorem lambda_separates {F : Type} [Field F] {q : ℕ} (h : 1 < q) :
    uniformizerSeries F ^ q ≠ uniformizerSeries F := by
  unfold uniformizerSeries
  rw [HahnSeries.single_pow]
  intro he
  have hh := congrArg (fun s : LaurentSeries F => s.coeff 1) he
  have hn : (1:ℤ) ≠ q := by omega
  simp [hn] at hh

theorem laurent_wall {F σ : Type} [Field F] [Fintype F] (i : σ) :
    let P := boundaryPoly F i (Fintype.card F)
    MvPolynomial.eval₂ (HahnSeries.C (Γ := ℤ)) (fun _ => uniformizerSeries F) P ≠ 0 ∧
    ∀ v : σ → F, MvPolynomial.eval v P = 0 := by
  constructor
  · change MvPolynomial.eval₂Hom _ _ _ ≠ 0
    simp only [boundaryPoly, map_sub, map_pow, MvPolynomial.eval₂Hom_X', ne_eq, sub_eq_zero]
    exact lambda_separates Fintype.one_lt_card
  · intro v
    simp [boundaryPoly, FiniteField.pow_card]

end LabuteMildnessAndTameGaloisSystems

end
