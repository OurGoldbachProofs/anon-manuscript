import AlgebraicLifting.MultiResultant.Dixon

/-! Specialization need not preserve the universal greatest common divisor.
For a scaled corner system the two exponents are exactly 9ab and 6ab. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant.Dixon

open EffectiveNS.Biprojective Finset
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S]
open Matrix

theorem scaled_minor (c : Index (degs a b) → ℤ) (m : ℤ)
    (e : Rows (degs a b) ↪ Cols (degs a b)) :
    ((macaulay (fun i => m * c i)).submatrix id e).det =
      m^(9*a*b) * ((macaulay c).submatrix id e).det := by
  have he : macaulay (fun i => m * c i) = m • macaulay c := by
    ext i j
    simp [macaulay,mul_sum,mul_ite]
  have hc : Fintype.card (Rows (degs a b)) = 9*a*b := by
    simp [Rows,width,degs]
    ring
  rw [he]
  change (m • (macaulay c).submatrix id e).det = _
  rw [Matrix.det_smul,hc]

theorem scaled_dixon (c : Index (degs a b) → ℤ) (m : ℤ) :
    (matrix (fun i => m * c i)).det = m^(6*a*b) * (matrix c).det := by
  have he : matrix (fun i => m * c i) = m^3 • matrix c := by
    ext i j
    simp only [matrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,Matrix.det_smul,size,← pow_mul,show 3*(2*a*b) = 6*a*b by ring]

theorem specialization_law (ha : 0 < a) (hb : 0 < b) (m : ℤ) :
    let c := fun i => m * Bi.endpoint (degs a b) 0 1 i
    (∀ q : ℤ, q ∣ m^(9*a*b) ↔ ∀ e : Rows (degs a b) ↪ Cols (degs a b),
      q ∣ ((macaulay c).submatrix id e).det) ∧
    ((matrix c).det = m^(6*a*b) ∨ (matrix c).det = -m^(6*a*b)) := by
  obtain ⟨e,_,he⟩ := Bi.triangular_minor (positive_table ha hb)
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  constructor
  · intro q
    constructor
    · intro h j
      rw [scaled_minor]
      exact dvd_mul_of_dvd_left h _
    intro h
    have he' := h e
    rw [scaled_minor,he,mul_one] at he'
    exact he'
  have hu := Bi.unit_value (positive_table ha hb) _ (resultant_dvd_minor
    (meets_of_pos (positive_table ha hb)))
  have hv : IsUnit (matrix (Bi.endpoint (degs a b) 0 1)).det := by
    rw [← dixon_specialization]
    rcases dixon_det_eq_resultant ha hb with H|H
    · rw [H]; exact hu
    rw [H,map_neg]
    exact hu.neg
  rw [scaled_dixon]
  rcases Int.isUnit_iff.mp hv with h|h <;> simp [h]

theorem specialization_counterexample :
    let c := fun i => 2 * Bi.endpoint (degs 1 1) 0 1 i
    (∀ e : Rows (degs 1 1) ↪ Cols (degs 1 1), (512:ℤ) ∣ ((macaulay c).submatrix id e).det) ∧
      ¬ (512:ℤ) ∣ (matrix c).det := by
  obtain ⟨h,g⟩ := specialization_law (a := 1) (b := 1) (by decide) (by decide) 2
  refine ⟨(h 512).mp (by norm_num),?_⟩
  rcases g with he|he <;> rw [he] <;> norm_num

end AlgebraicLifting.MultiResultant.Dixon
