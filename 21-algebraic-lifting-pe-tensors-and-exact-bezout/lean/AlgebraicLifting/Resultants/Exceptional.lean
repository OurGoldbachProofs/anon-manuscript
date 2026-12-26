import AlgebraicLifting.Resultants.Conics

/-! Explicit correction factors and a base point of the determinant quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix
variable {R : Type*} [CommRing R]

def pairUnit : Layer (critical conicLinesDegrees)
    (conicLinesDegrees 1 + conicLinesDegrees 2) :=
  ⟨0, by rw [mem_layers,map_zero]; rfl⟩

def singleRelation : Relations conicLinesDegrees := .inr (.inr pairUnit)

theorem minor_conic_lines (f : Fin 3 → Form R) :
    (macaulayMinor conicLinesDegrees f).det = linearCoeff (f 1) 1 := by
  have hc := Fintype.card_le_one_iff.mp conic_dimensions.2.2.1.le
  let _ : Unique (Relations conicLinesDegrees) := ⟨⟨singleRelation⟩,fun i => hc i _⟩
  rw [det_unique]
  change macaulayMatrix _ _ (pairRow (d := conicLinesDegrees) 1 2 pairUnit)
    (pairRow 1 2 pairUnit) = _
  rw [pair_entry_eq f _ _ _ _ _ (pair_tag_one conicLines_positive _)]
  simp only [pairUnit,add_zero,monomial_zero',map_one,mul_one]
  rfl

def pairLeft : Layer (critical conicsLineDegrees)
    (conicsLineDegrees 0 + conicsLineDegrees 2) :=
  ⟨0, by rw [mem_layers,map_zero]; rfl⟩

def pairRight : Layer (critical conicsLineDegrees)
    (conicsLineDegrees 1 + conicsLineDegrees 2) :=
  ⟨0, by rw [mem_layers,map_zero]; rfl⟩

def doubleRelation : Fin 2 → Relations conicsLineDegrees :=
  ![.inr (.inl pairLeft),.inr (.inr pairRight)]

def doubleEquiv : Fin 2 ≃ Relations conicsLineDegrees :=
  Equiv.ofBijective doubleRelation (by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,conic_dimensions.2.2.2.2.2]
    exact ⟨by intro i j; fin_cases i <;> fin_cases j <;> simp [doubleRelation], rfl⟩)

def pureQuadratic (p : Form R) (i : Fin 3) := p.coeff (Finsupp.single i 2)

theorem minor_conics_line (f : Fin 3 → Form R) :
    (macaulayMinor conicsLineDegrees f).det =
      pureQuadratic (f 0) 0 * pureQuadratic (f 1) 1 -
      pureQuadratic (f 1) 0 * pureQuadratic (f 0) 1 := by
  have he : (macaulayMinor conicsLineDegrees f).submatrix doubleEquiv doubleEquiv =
      !![pureQuadratic (f 0) 0, pureQuadratic (f 1) 0;
         pureQuadratic (f 0) 1, pureQuadratic (f 1) 1] := by
    apply Matrix.ext
    intro i j
    change macaulayMatrix conicsLineDegrees f (overlap (doubleRelation i))
        (overlap (doubleRelation j)) = _
    fin_cases i <;> fin_cases j
    all_goals
      simp [doubleRelation,overlap]
      first | rw [pair_entry_eq _ _ _ _ _ _ (pair_tag_zero _ _)]
            | rw [pair_entry_eq _ _ _ _ _ _ (pair_tag_one conicsLine_positive _)]
      simp only [pairLeft,pairRight,add_zero,monomial_zero',map_one,mul_one]
      rfl
  rw [← det_submatrix_equiv_self doubleEquiv,he,det_fin_two]
  rfl

/-- Specializing first and forming the quotient in a field would give zero over zero.
The two lines meet at [1:0:0], which is off the conic in every characteristic. -/
theorem exceptional_conic (K : Type) [Field K] [IsAlgClosed K] :
    let f : Fin 3 → Form K := ![X 0 ^ 2, X 2, X 1]
    (macaulayMatrix conicLinesDegrees f).det = 0 ∧
    (macaulayMinor conicLinesDegrees f).det = 0 ∧
    macaulayRes conicLinesDegrees conicLines_positive f ≠ 0 := by
  intro f
  have hf (i : Fin 3) : (f i).IsHomogeneous (conicLinesDegrees i) := by
    fin_cases i
    · exact isHomogeneous_X_pow _ _
    · exact isHomogeneous_X _ _
    exact isHomogeneous_X _ _
  have he : (macaulayMinor conicLinesDegrees f).det = 0 := by
    rw [minor_conic_lines]
    change (X 2 : Form K).coeff (Finsupp.single 1 1) = 0
    rw [show (X 2 : Form K) = X (2 : Fin 3) ^ 1 by rw [pow_one],coeff_X_pow,ite_eq_right]
    exact fun h => (by decide : (2 : Fin 3) ≠ 1) (Finsupp.single_left_injective one_ne_zero h)
  rw [macaulay_specialize conicLines_positive hf,he,zero_mul]
  refine ⟨rfl,rfl,?_⟩
  rw [Ne,macaulay_iff conicLines_positive hf]
  rintro ⟨x,hx,h⟩
  apply hx
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp [f] at h₀ h₁ h₂
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂]

end AlgebraicLifting.Resultants
