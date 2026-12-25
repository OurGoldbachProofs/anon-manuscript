import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinQuadratic

/-- Two primitive rows giving integral coordinates determine one slope modulo
the absolute determinant. The unimodular completion is given by i and j. -/
theorem slope (a b c d i j x y : ℤ) (h : a*i+b*j=1) :
    c*x+d*y-(c*i+d*j)*(a*x+b*y) = (a*d-b*c)*(i*y-j*x) := by
  linear_combination -(c*x+d*y)*h

theorem slope_inv (a b c d i j u v : ℤ) (h : a*i+b*j=1) (k : c*u+d*v=1) :
    (c*i+d*j)*(a*u+b*v)-1 = (a*d-b*c)*(j*u-i*v) := by
  linear_combination (c*u+d*v)*h + k

/-- Determinants of vectors in one congruence lattice are multiples of its index. -/
theorem determinant_divisor (x y x' y' r D : ℤ)
    (h : D ∣ y-r*x) (h' : D ∣ y'-r*x') : D ∣ x*y'-y*x' := by
  convert dvd_sub (dvd_mul_of_dvd_right h' x) (dvd_mul_of_dvd_left h x') using 1
  ring

/-- Cramer's coordinates when counting other bases of the same lattice. -/
theorem basis_coordinates (a b c d u v : ℤ) :
    (a*d-b*c)*u = (u*d-v*c)*a+(a*v-b*u)*c ∧
    (a*d-b*c)*v = (u*d-v*c)*b+(a*v-b*u)*d := by
  constructor <;> ring

/-- Exact 2-norm identity for a synthesis against orthogonal unit columns. -/
theorem orthogonal_energy {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    [DecidableEq ι] (z : ι → ℂ) (A : ι → κ → ℂ) (m : ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∑ r ∈ t, A i r * star (A j r) =
      if i = j then m else 0) :
    ∑ r ∈ t, (∑ i ∈ s, z i * A i r) * star (∑ i ∈ s, z i * A i r) =
      ∑ i ∈ s, z i * star (z i) * m := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem i hi]
  · calc
      _ = z i * star (z i) * ∑ r ∈ t, A i r * star (A i r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by rw [h i hi i hi, ite_eq_left rfl]
  · intro j hj hne
    calc
      _ = z j * star (z i) * ∑ r ∈ t, A j r * star (A i r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = 0 := by rw [h j hj i hi, ite_eq_right hne, mul_zero]

/-- Squared determinant denominator in the multiplicity and slope bounds. -/
theorem slope_sum {ι : Type*} (s : Finset ι) (z : ι → ℝ) (D A B Y : ℝ)
    (hd : 0 < D) (ha : 0 ≤ A) (_hy : 0 ≤ Y)
    (hcard : (s.card : ℝ) ≤ D) (he : ∑ i ∈ s, z i ^ 2 ≤ Y^2)
    (hm : A*D^2 ≤ B^4) :
    (D*A*∑ i ∈ s, z i)^2 * D ≤ B^8*Y^2 := by
  have hc : (∑ i ∈ s, z i)^2 ≤ D*Y^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) z
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul hcard he (by positivity) hd.le)
  calc
    _ = (D*A)^2*(∑ i ∈ s, z i)^2 * D := by ring
    _ ≤ (D*A)^2*(D*Y^2)*D := by gcongr
    _ = (A*D^2)^2*Y^2 := by ring
    _ ≤ (B^4)^2*Y^2 := by gcongr
    _ = _ := by ring

/-- The divisor average of the squared principal term after splitting at T/g. -/
theorem principal_tail (T Y g k : ℝ) (ht : 0 < T) (hg : 0 < g)
    (_hy : 0 ≤ Y) (hk : T/g ≤ k) :
    (Y/(g*k))^2 ≤ Y^2/(g*T*k) := by
  have hk' := lt_of_lt_of_le (div_pos ht hg) hk
  have h := (div_le_iff₀ hg).mp hk
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg Y)]

/-- Scale selection for the two-coordinate correlation, after squaring. -/
theorem dispersion_range (b t : ℚ) (lo : 1/4 ≤ b) (hi : b ≤ 1/2)
    (ht : t = 1/4) :
    1/4 ≤ b ∧ 1/4 ≤ (1-b)/2 ∧ 1/4 ≤ t ∧ 1/4 ≤ 1-3*t := by
  exact ⟨lo, by linarith, by linarith, by linarith⟩

theorem assembly (d r u v : ℚ) (hd : d = 1/28) (hr : r ≤ 1/2)
    (hu : u+v ≤ 4*d) (hv : 0 ≤ v) :
    1/2+r/2+1/8 ≤ 7/8 ∧ 7/8+(u+v)/2 ≤ 1-d ∧
    1/2+r/2+u+max v d ≤ 1-d ∧ 1-2*d = 13/14 := by
  rcases le_total v d with h|h
  · rw [max_eq_right h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [max_eq_left h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩


/-- Use the first moment of multiplicities as well as the pointwise bound.
The resulting estimate is uniform even in small determinant shells. -/
theorem weighted_slopes {ι : Type*} (s : Finset ι) (m z : ι → ℝ) (D B U : ℝ)
    (hn : ∀ i ∈ s, 0 ≤ m i)
    (h1 : ∑ i ∈ s, m i ≤ B^2) (h2 : ∀ i ∈ s, D^2*m i ≤ B^4)
    (he : ∑ i ∈ s, z i ^ 2 ≤ U^2) :
    D^2*(∑ i ∈ s, m i*z i)^2 ≤ B^6*U^2 := by
  have h : D^2*(∑ i ∈ s, m i^2) ≤ B^6 := by
    calc
      _ ≤ B^4 * ∑ i ∈ s, m i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        nlinarith only [mul_le_mul_of_nonneg_right (h2 i hi) (hn i hi)]
      _ ≤ B^4*B^2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ D^2*((∑ i ∈ s, m i^2)*(∑ i ∈ s, z i^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq s m z) (sq_nonneg D)
    _ = D^2*(∑ i ∈ s, m i^2)*(∑ i ∈ s, z i^2) := by ring
    _ ≤ _ := mul_le_mul h he (by positivity) (by positivity)

end ThinQuadratic
#print axioms ThinQuadratic.slope
#print axioms ThinQuadratic.slope_inv
#print axioms ThinQuadratic.determinant_divisor
#print axioms ThinQuadratic.basis_coordinates
#print axioms ThinQuadratic.orthogonal_energy
#print axioms ThinQuadratic.slope_sum
#print axioms ThinQuadratic.principal_tail
#print axioms ThinQuadratic.dispersion_range
#print axioms ThinQuadratic.assembly
#print axioms ThinQuadratic.weighted_slopes
