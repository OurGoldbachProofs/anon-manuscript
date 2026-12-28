import BostonMarkinMinimalRamificationLifting.BmrSharpness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

def parameter (F : Type) [Field F] : LaurentSeries F := HahnSeries.single 1 1

theorem lambda_separates {F : Type} [Field F] {q : ℕ} (h : 1 < q) :
    parameter F ^ q ≠ parameter F := by
  unfold parameter
  rw [HahnSeries.single_pow]
  intro he
  have hh := congrArg (fun s : LaurentSeries F => s.coeff 1) he
  have hn : (1:ℤ) ≠ q := by omega
  simp [hn] at hh

theorem laurent_wall {F σ : Type} [Field F] [Fintype F] (i : σ) :
    let P := frobeniusWall F i (Fintype.card F)
    eval₂ (HahnSeries.C (Γ := ℤ)) (fun _ => parameter F) P ≠ 0 ∧
    ∀ v : σ → F, eval v P = 0 := by
  constructor
  · change eval₂Hom _ _ _ ≠ 0
    simp only [frobeniusWall, map_sub, map_pow, eval₂Hom_X', ne_eq, sub_eq_zero]
    exact lambda_separates Fintype.one_lt_card
  · intro v
    simp [frobeniusWall, FiniteField.pow_card]

end BostonMarkinMinimalRamificationLifting

end
