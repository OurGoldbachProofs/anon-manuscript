import AlgebraicLifting.Resultants.LineSection
import AlgebraicLifting.Resultants.BinaryConics

/-! Exact projective tests for degrees (2,1,1) and (2,2,1), including zero equations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

def conicLinesDegrees : Fin 3 → ℕ := ![2,1,1]
def conicsLineDegrees : Fin 3 → ℕ := ![2,2,1]

theorem conicLines_positive (i : Fin 3) : 0 < conicLinesDegrees i := by
  fin_cases i <;> decide

theorem conicsLine_positive (i : Fin 3) : 0 < conicsLineDegrees i := by
  fin_cases i <;> decide

theorem conic_dimensions :
    critical conicLinesDegrees = 2 ∧ Fintype.card (Rows conicLinesDegrees) = 6 ∧
    Fintype.card (Relations conicLinesDegrees) = 1 ∧
    critical conicsLineDegrees = 3 ∧ Fintype.card (Rows conicsLineDegrees) = 10 ∧
    Fintype.card (Relations conicsLineDegrees) = 2 := by
  rw [rows_card,rows_card,relations_card conicLines_positive,relations_card conicsLine_positive]
  decide

variable {K : Type} [Field K] [IsAlgClosed K] {f : Fin 3 → Form K}

theorem conic_line_line_iff (h₀ : (f 0).IsHomogeneous 2)
    (h₁ : (f 1).IsHomogeneous 1) (h₂ : (f 2).IsHomogeneous 1) :
    macaulayRes conicLinesDegrees conicLines_positive f = 0 ↔ projectiveZero f := by
  apply macaulay_iff
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem conic_conic_line_iff (h₀ : (f 0).IsHomogeneous 2)
    (h₁ : (f 1).IsHomogeneous 2) (h₂ : (f 2).IsHomogeneous 1) :
    macaulayRes conicsLineDegrees conicsLine_positive f = 0 ↔ projectiveZero f := by
  apply macaulay_iff
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem conic_line_line_test (h₀ : (f 0).IsHomogeneous 2)
    (h₁ : (f 1).IsHomogeneous 1) (h₂ : (f 2).IsHomogeneous 1) :
    projectiveZero f ↔ f 2 = 0 ∨ ∃ L : LineFrame (f 2),
      conicLinearTest (pencil L.u L.v (f 0)) (pencil L.u L.v (f 1)) = 0 := by
  have hf : ∀ i, (f i).IsHomogeneous (conicLinesDegrees i) := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    exact h₂
  rw [← conic_line_line_iff h₀ h₁ h₂,line_section_iff conicLines_positive hf rfl]
  simp only [show conicLinesDegrees 0 = 2 from rfl,show conicLinesDegrees 1 = 1 from rfl,
    binary_conic_linear]

theorem conic_conic_line_test (h₀ : (f 0).IsHomogeneous 2)
    (h₁ : (f 1).IsHomogeneous 2) (h₂ : (f 2).IsHomogeneous 1) :
    projectiveZero f ↔ f 2 = 0 ∨ ∃ L : LineFrame (f 2),
      conicConicTest (pencil L.u L.v (f 0)) (pencil L.u L.v (f 1)) = 0 := by
  have hf : ∀ i, (f i).IsHomogeneous (conicsLineDegrees i) := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    exact h₂
  rw [← conic_conic_line_iff h₀ h₁ h₂,line_section_iff conicsLine_positive hf rfl]
  simp only [show conicsLineDegrees 0 = 2 from rfl,show conicsLineDegrees 1 = 2 from rfl,
    binary_conic_conic]

end AlgebraicLifting.Resultants
