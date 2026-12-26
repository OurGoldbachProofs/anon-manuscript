import AlgebraicLifting.Resultants.CorrectionDet

/-! Multiplicative determinant identities. The diagonal power system fixes all signs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open Matrix MvPolynomial
set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] {d : Fin 3 → ℕ} {f : Fin 3 → Form R}

abbrev Augmented (d : Fin 3 → ℕ) := Rows d ⊕ Relations d

def project (d : Fin 3 → ℕ) (k : Fin 3) (f : Fin 3 → Form R) :
    Matrix (Augmented d) (Cols d) R :=
  fromRows (fullMatrix d f) (extractor d k)

def includeCols (d : Fin 3 → ℕ) (f : Fin 3 → Form R) (T : Matrix (Cols d) (Rows d) R) :
    Matrix (Cols d) (Augmented d) R :=
  fromCols T (koszul d f)

def preferred (d : Fin 3 → ℕ) : Matrix (Cols d) (Rows d) R := selector pivot

theorem powers_hom (d : Fin 3 → ℕ) :
    ∀ i, (powers d i : Form R).IsHomogeneous (d i) := fun _ => isHomogeneous_X_pow _ _

theorem project_diag (hd : ∀ i, 0 < d i) :
    project d 2 (powers d : Fin 3 → Form R) * includeCols d (powers d : Fin 3 → Form R) (preferred d) = 1 := by
  rw [project,includeCols,fromRows_mul_fromCols,fullMatrix_koszul (powers_hom d),
    ← correction,correction_powers hd,preferred, extractor_pivot,mul_selector]
  change fromBlocks (macaulayMatrix d (fun i => (X i : Form R) ^ d i)) 0 0
    (1 : Matrix (Relations d) (Relations d) R) = 1
  rw [macaulay_powers, fromBlocks_one]

theorem include_diag (hd : ∀ i, 0 < d i) :
    includeCols d (powers d : Fin 3 → Form R) (preferred d) * project d 2 (powers d : Fin 3 → Form R) = 1 := by
  have hc : Fintype.card (Augmented d) = Fintype.card (Cols d) := by
    unfold Augmented
    rw [Fintype.card_sum,columns_card hd]
  exact (mul_eq_one_comm_of_card_eq _ _ _ hc).mp (project_diag hd)

def upperDet (d : Fin 3 → ℕ) (k : Fin 3) (f : Fin 3 → Form R) : R :=
  (project d k f * includeCols d (powers d : Fin 3 → Form R) (preferred d)).det

def lowerDet (d : Fin 3 → ℕ) (f : Fin 3 → Form R) (T : Matrix (Cols d) (Rows d) R) : R :=
  (project d 2 (powers d : Fin 3 → Form R) * includeCols d f T).det

theorem det_complex (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (k : Fin 3) (T : Matrix (Cols d) (Rows d) R) :
    upperDet d k f * lowerDet d f T = (fullMatrix d f * T).det * (correction d k f).det := by
  rw [upperDet,lowerDet,← Matrix.det_mul, Matrix.mul_assoc,← Matrix.mul_assoc (includeCols _ _ _),
    include_diag hd, Matrix.one_mul,project,includeCols,fromRows_mul_fromCols,
    fullMatrix_koszul hf,det_fromBlocks_zero₁₂]
  rfl

theorem upper_preferred (hd : ∀ i, 0 < d i) (f : Fin 3 → Form R) :
    upperDet d 2 f = (macaulayMatrix d f).det := by
  rw [upperDet,project,includeCols,fromRows_mul_fromCols,← correction,correction_powers hd,
    preferred, extractor_pivot,det_fromBlocks_zero₂₁,det_one,mul_one,mul_selector]
  rfl

theorem lower_preferred (d : Fin 3 → ℕ) (f : Fin 3 → Form R) :
    lowerDet d f (preferred d) = (correction d 2 f).det := by
  rw [lowerDet,project,includeCols,fromRows_mul_fromCols,preferred,extractor_pivot,
    det_fromBlocks_zero₂₁,mul_selector]
  change (macaulayMatrix d (fun i => (X i : Form R) ^ d i)).det * _ = _
  rw [macaulay_powers, det_one,one_mul]
  rfl

theorem cross_correction (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (k : Fin 3) :
    upperDet d k f * (correction d 2 f).det =
      (macaulayMatrix d f).det * (correction d k f).det := by
  have h := det_complex hd hf k (preferred d)
  rw [lower_preferred,preferred,mul_selector] at h
  exact h

theorem cross_minor (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (c : Rows d → Cols d) :
    (macaulayMatrix d f).det * lowerDet d f (selector c) =
      ((fullMatrix d f).submatrix id c).det * (correction d 2 f).det := by
  have h := det_complex hd hf 2 (selector c)
  rw [upper_preferred hd, mul_selector] at h
  exact h

end AlgebraicLifting.Resultants
