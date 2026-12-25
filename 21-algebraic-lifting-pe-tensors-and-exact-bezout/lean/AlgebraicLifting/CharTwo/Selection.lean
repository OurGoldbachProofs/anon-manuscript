import AlgebraicLifting.CharTwo.Closed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer.Selection
open Matrix AlgebraicLifting.CharTwo.Graph
abbrev F := ZMod 2
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) F
variable {k : ℕ}

def defect (W : Mat k) (e : Fin k → F) : Mat k :=
  Matrix.of fun i j => W i j + W j i + (e i * e j + if i = j then e i else 0)

def upper (U : Mat k) : Mat k := Matrix.of fun i j => if i < j then U i j else 0

theorem polar (W : Mat k) (e : Fin k → F) :
    upper (defect W e) + (upper (defect W e))ᵀ = defect W e := by
  have h (x : F) : x*x = x := by revert x; decide
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [upper,hij,not_lt_of_ge hij.le]
  · subst j
    simp [upper,defect,h,CharTwo.add_self_eq_zero]
  · simp [upper,Function.swap,hij,not_lt_of_ge hij.le,defect,hij.ne,hij.ne',mul_comm,add_comm]

def correction (U P : Mat k) : Mat k :=
  U + U * P + (U * P)ᵀ + Pᵀ * U * P

theorem correctionPolar (U P : Mat k) (h : Pᵀ * (U + Uᵀ) * P = 0) :
    correction U P + (correction U P)ᵀ = U + Uᵀ := by
  rw [Matrix.mul_add, Matrix.add_mul] at h
  have ht : (Pᵀ * U * P)ᵀ = Pᵀ * Uᵀ * P := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simp only [correction, transpose_add, transpose_transpose, ht]
  ext i j
  have hh := congrArg (fun M => M i j) h
  simp only [Matrix.add_apply, Matrix.zero_apply] at *
  grind

theorem rowAdd (U W : Mat k) (i : Fin k) (v : Fin k → V F) :
    row ((U+W) i) v = row (U i) v + row (W i) v := by
  simp [AlgebraicLifting.CharTwo.Graph.row,add_smul,Finset.sum_add_distrib]

theorem correctionZero (U P : Mat k) (h : Pᵀ * (U + Uᵀ) * P = 0)
    (v : Fin k → V F) (hv : ∀ j, row (P j) v = v j) (i : Fin k) :
    row (correction U P i) v = 0 := by
  have he : Pᵀ * U * P = (U * P)ᵀ * P := by
    rw [Matrix.mul_add, Matrix.add_mul] at h
    rw [transpose_mul]
    ext j l
    exact CharTwo.add_eq_zero.mp (congrArg (fun M => M j l) h)
  have hp (T : Mat k) : row ((T * P) i) v = row (T i) v := by
    rw [Data.row_mul, funext hv]
  rw [correction,he,rowAdd,rowAdd,rowAdd,hp,hp]
  ext j
  simp [CharTwo.add_self_eq_zero]

/-- A scalar subspace on which the alternating discrepancy vanishes.
The fixed space of P is used, so no choice of basis or full-rank hypothesis is needed. -/
theorem universalRestricted (W P : Mat k) (e s : Fin k → F) (line : V F)
    (C : Fin k → V F ≃ₗ[F] V F) (hc : ∀ i a b, pair (C i a) (C i b) = pair a b)
    (hP : Pᵀ * defect W e * P = 0) :
    ∃ z : Fin k → F, ∀ v : Fin k → V F, (∀ i, row (P i) v = v i) →
      (∃ a : F, row e v = a • line) →
      (∀ i, C i (row (W i) v) = (A (s i) (e i) (z i)).mulVec (C i (v i))) → v = 0 := by
  let U := upper (defect W e)
  have hu : U + Uᵀ = defect W e := polar W e
  have h : Pᵀ * (U + Uᵀ) * P = 0 := by rw [hu,hP]
  let R := correction U P
  have hr : R + Rᵀ = defect W e := (correctionPolar U P h).trans hu
  have hrec (i j : Fin k) :
      (W+R) i j + (W+R) j i = e i * e j + (if i = j then e i else 0) := by
    have he := congrArg (fun M => M i j) hr
    simp only [Matrix.add_apply,transpose_apply,defect,of_apply] at *
    grind
  let D : Data F k := ⟨e,s,W+R,C,line,hc,hrec⟩
  obtain ⟨z,hz⟩ := AlgebraicLifting.CharTwo.Frequency.universalBinary_closed k D
  refine ⟨z,fun v hv ha hs => hz v ha fun i => ?_⟩
  change C i (row ((W+R) i) v) = _
  rw [rowAdd, show row (R i) v = 0 from correctionZero U P h v hv i, add_zero]
  exact hs i

end AlgebraicLifting.CharTwo.Transfer.Selection
