import AlgebraicLifting.OddTensor.LiftRational

/-! # The exterior product as an alternating trilinear form -/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

variable {F : Type} [Field F]

theorem skew_pair {D : Square n F} (hd : Dᵀ = -D) (x y : Fin n → F) :
    D.toBilin' x y = -D.toBilin' y x := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec,
    ← mulVec_transpose, hd, neg_mulVec, neg_dotProduct, dotProduct_comm]

def wedgeValue (D : Square n F) (v : Fin n → F) (x : Fin 3 → Fin n → F) : F :=
  D.toBilin' (x 1) (x 2) * (x 0 ⬝ᵥ v) + D.toBilin' (x 2) (x 0) * (x 1 ⬝ᵥ v) +
    D.toBilin' (x 0) (x 1) * (x 2 ⬝ᵥ v)

theorem wedgeValue_degenerate (h₂ : (2 : F) ≠ 0) {D : Square n F} (hd : Dᵀ = -D)
    (v : Fin n → F) (x : Fin 3 → Fin n → F) {i j : Fin 3} (he : x i = x j) (hne : i ≠ j) :
    wedgeValue D v x = 0 := by
  have diag (u : Fin n → F) : D.toBilin' u u = 0 := by
    have h := eq_neg_iff_add_eq_zero.mp (skew_pair hd u u)
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left h₂
  have dup : x 0 = x 1 ∨ x 1 = x 2 ∨ x 2 = x 0 := by
    fin_cases i <;> fin_cases j <;> simp at he hne <;> tauto
  unfold wedgeValue
  rcases dup with h | h | h
  · rw [h, diag, skew_pair hd (x 2) (x 1)]
    ring
  · rw [h, diag, skew_pair hd (x 2) (x 0)]
    ring
  · rw [h, diag, skew_pair hd (x 1) (x 0)]
    ring

/-- The alternating three-form D ∧ v in the standard shuffle convention. -/
def wedgeForm (h₂ : (2 : F) ≠ 0) (D : Square n F) (hd : Dᵀ = -D) (v : Fin n → F) :
    AlternatingMap F (Fin n → F) F (Fin 3) where
  toFun := wedgeValue D v
  map_update_add' := by
    intro dec x i u w
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst dec
    fin_cases i <;> simp [wedgeValue, add_dotProduct] <;> ring
  map_update_smul' := by
    intro dec x i c u
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst dec
    fin_cases i <;> simp [wedgeValue, smul_dotProduct] <;> ring
  map_eq_zero_of_eq' := fun x _ _ he hne => wedgeValue_degenerate h₂ hd v x he hne

theorem wedgeForm_basis (h₂ : (2 : F) ≠ 0) (D : Square n F) (hd : Dᵀ = -D)
    (v : Fin n → F) (f : Fin 3 → Fin n) :
    wedgeForm h₂ D hd v (fun i => Pi.basisFun F (Fin n) (f i)) =
      wedge D v (f 0) (f 1) (f 2) := by
  change wedgeValue D v (fun i => Pi.basisFun F (Fin n) (f i)) = _
  simp [wedgeValue, wedge, Matrix.toBilin'_apply', single_dotProduct, Matrix.col]

theorem wedgeForm_zero (h₂ : (2 : F) ≠ 0) (D : Square n F) (hd : Dᵀ = -D) (v : Fin n → F) :
    wedgeForm h₂ D hd v = 0 ↔ ∀ i j k, wedge D v i j k = 0 := by
  constructor
  · intro he i j k
    have e := wedgeForm_basis h₂ D hd v ![i,j,k]
    rw [he, zero_apply] at e
    exact e.symm
  · intro h
    apply (Pi.basisFun F (Fin n)).ext_alternating
    intro f _
    rw [wedgeForm_basis, zero_apply, h]

theorem alternating_odd_exterior (hp : 3 ≤ p) (hn : Odd n) (L : Square n (ZMod p)[X]) :
    let D := rational ((skew L).map derivative)
    ∃ hd : Dᵀ = -D, Universal Alternating L ↔ Stationary (sym L) ∧
      ∀ v ∈ Set.range (rational (sym L)).mulVec, wedgeForm (rational_two_ne hp) D hd v = 0 := by
  intro D
  have hd : Dᵀ = -D := by
    simpa [D] using skew_direction (skew_isSkew L) 1
  refine ⟨hd, ?_⟩
  simp only [alternating_odd_image hp hn, ImageCondition, wedgeForm_zero, D]

end AlgebraicLifting.OddTensor.Lift
