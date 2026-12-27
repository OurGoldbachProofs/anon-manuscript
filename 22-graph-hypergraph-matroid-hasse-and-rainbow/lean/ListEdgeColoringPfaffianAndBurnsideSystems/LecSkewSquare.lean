import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewStandard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {R : Type} [CommRing R] {m : ℕ}

/-- Squaring the unnormalized Pfaffian on a congruence of the standard form. -/
theorem raw_sq_congr (P : Matrix (Slots m) (Slots m) R) :
    raw (P.transpose * (standard R m * P)) ^ 2 =
      (2 ^ m * (m.factorial : R)) ^ 2 * (P.transpose * (standard R m * P)).det := by
  rw [raw_congr, standard_raw, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    standard_det, one_mul, mul_pow, pow_two P.det]

/-- Fraction-free Pfaffian determinant identity. The proof permits singular A. -/
theorem raw_sq [IsDomain R] {A : Matrix (Slots m) (Slots m) R} (ha : Alternating A) :
    raw A ^ 2 = (2 ^ m * (m.factorial : R)) ^ 2 * A.det := by
  obtain ⟨k,P,hk,h⟩ := normal_form ha
  have he := raw_sq_congr P
  rw [← h, raw_smul, mul_pow, ← pow_mul, Matrix.det_smul, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_left_comm _ (k ^ (m * 2))] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hk) he

theorem divided_square {K : Type} [Field K] {A : Matrix (Slots m) (Slots m) K}
    (ha : Alternating A) (h : 2 ^ m * (m.factorial : K) ≠ 0) :
    (raw A / (2 ^ m * (m.factorial : K))) ^ 2 = A.det := by
  rw [div_pow, raw_sq ha, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ h)]

end Lec.Skew

