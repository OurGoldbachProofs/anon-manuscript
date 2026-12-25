import AlgebraicLifting.OddTensor.LiftDirection

/-! # Covariance of the wedge condition over an arbitrary field -/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

open Finset
variable {F : Type} [Field F]

def ImageCondition (H D : Square n F) : Prop :=
  ∀ v ∈ Set.range H.mulVec, ∀ i j k, wedge D v i j k = 0

theorem image_iff_columns (H D : Square n F) :
    ImageCondition H D ↔ ∀ i j k l, wedge D (H.col l) i j k = 0 := by
  constructor
  · intro h i j k l
    apply h
    exact ⟨Pi.single l 1, by simp [mulVec_single]⟩
  · rintro h _ ⟨x, rfl⟩ i j k
    have e : wedge D (H *ᵥ x) i j k = ∑ l, wedge D (H.col l) i j k * x l := by
      simp only [wedge, Matrix.col, Matrix.transpose_apply, mulVec_apply, Matrix.row,
        dotProduct, add_mul, mul_sum, sum_add_distrib, mul_assoc]
    rw [e]
    exact sum_eq_zero (fun l _ => by rw [h, zero_mul])

theorem rotate_sum (f : Fin n → Fin n → Fin n → F) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [sum_comm (f := fun c a => ∑ b, f a b c)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem wedge_congruence (U D : Square n F) (v : Fin n → F) (i j k : Fin n) :
    wedge (U * D * Uᵀ) (U *ᵥ v) i j k =
      ∑ a, ∑ b, ∑ c, U i a * U j b * U k c * wedge D v a b c := by
  let term := fun (r s t a b c : Fin n) => U r a * U s b * U t c * (D b c * v a)
  have e (r s t) : (U * D * Uᵀ) s t * (U *ᵥ v) r =
      ∑ a, ∑ b, ∑ c, term r s t a b c := by
    rw [rotate_sum (term r s t), sum_comm (f := fun c a => ∑ b, term r s t a b c)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mulVec_apply, Matrix.row, dotProduct]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact sum_congr rfl fun b _ => by unfold term; ring
  unfold wedge
  rw [e i j k, e j k i, e k i j, rotate_sum (term j k i),
    rotate_sum (term k i j), rotate_sum (fun a b c => term k i j b c a)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  unfold term
  ring

theorem ImageCondition.transform {H D : Square n F} (h : ImageCondition H D) (U : Square n F) :
    ImageCondition (U * H * Uᵀ) (U * D * Uᵀ) := by
  rintro _ ⟨x, rfl⟩ i j k
  rw [← mulVec_mulVec, ← mulVec_mulVec, wedge_congruence]
  have he := h _ (Set.mem_range_self (f := H.mulVec) (Uᵀ *ᵥ x))
  simp only [he, mul_zero, Finset.sum_const_zero]

theorem image_congruence_iff (H D U : Square n F) (hu : IsUnit U.det) :
    ImageCondition H D ↔ ImageCondition (U * H * Uᵀ) (U * D * Uᵀ) := by
  refine ⟨fun h => h.transform U, fun h => ?_⟩
  have e (M : Square n F) : U⁻¹ * (U * M * Uᵀ) * U⁻¹ᵀ = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul U hu, Matrix.one_mul,
      Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul U hu, transpose_one, Matrix.mul_one]
  simpa only [e] using h.transform U⁻¹

def ActiveCondition (a : Fin n → F) (D : Square n F) : Prop :=
  ∀ i, a i ≠ 0 → ∀ j k, j ≠ i → k ≠ i → D j k = 0

theorem image_diagonal_iff (h₂ : (2 : F) ≠ 0) (a : Fin n → F) (D : Square n F) (hd : Dᵀ = -D) :
    ImageCondition (diagonal a) D ↔ ActiveCondition a D := by
  rw [image_iff_columns]
  have hs (i j : Fin n) : D j i = -D i j := congrArg (fun M => M i j) hd
  constructor
  · intro h i hi j k hji hki
    have e := h i j k i
    simp [wedge, Matrix.col, hji, hki, hi] at e
    exact e
  · intro h i j k l
    by_cases he : a l = 0
    · have hz : (diagonal a).col l = 0 := by
        ext b
        by_cases hb : b = l <;> simp [Matrix.col, hb, he]
      rw [hz]
      simp [wedge]
    have e := h l he
    have h₀ : D l l = 0 := by
      have hl := eq_neg_iff_add_eq_zero.mp (hs l l)
      rw [← two_mul] at hl
      exact (mul_eq_zero.mp hl).resolve_left h₂
    by_cases hi : i = l <;> by_cases hj : j = l <;> by_cases hk : k = l <;>
      simp [wedge, Matrix.col, hi, hj, hk, e, h₀, hs l i, hs l j, hs l k]

theorem diagonalize (h₂ : (2 : F) ≠ 0) (H : Square n F) (hH : H.IsSymm) :
    ∃ (U : Square n F) (a : Fin n → F), IsUnit U.det ∧ U * H * Uᵀ = diagonal a := by
  let _ := invertibleOfNonzero h₂
  have hb := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr hH))
  rw [Module.finrank_fin_fun] at hb
  obtain ⟨b, hb⟩ := hb
  let U : Square n F := Matrix.of b
  have hu : IsUnit U.det := (isUnit_iff_isUnit_det U).mp
    (linearIndependent_row_iff_isUnit.mp b.linearIndependent)
  have hdiag : (U * H * Uᵀ).IsDiag := by
    intro i j hij
    have e : H.toBilin' (b i) (b j) = 0 := hb hij
    rw [Matrix.toBilin'_apply, sum_comm] at e
    simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul] using e
  exact ⟨U, _, hu, hdiag.diagonal_diag.symm⟩

end AlgebraicLifting.OddTensor.Lift
