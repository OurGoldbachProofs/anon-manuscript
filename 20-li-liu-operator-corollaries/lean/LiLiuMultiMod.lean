import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LiLiuMultiMod

/-- Combining the character sums before taking absolute values. -/
theorem multiplierAtThree (c : ℕ → ℝ) (hc : c 1 = 1)
    (n : ℕ) (h : 3 ∣ n) :
    (∑ k ∈ Nat.divisors 3, if Nat.Coprime k n then c k else 0) = 1 := by
  have hd : Nat.divisors 3 = {1,3} := by decide
  have hn : ¬ Nat.Coprime 3 n := by
    intro e
    have : 3 ∣ 1 := e.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 3) h
    omega
  simp [hd, hn, hc]

theorem powerPair (r : ℕ) : 3 + 3^(r+1) = 3 * (3^r + 1) ∧
    Nat.Coprime 3 (3^(r+1) + 1) := by
  constructor
  · ring
  · rw [pow_succ, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    simp

/-- A matched plateau eliminates the model, both in and out of the compression. -/
theorem plateau (p q v w : ℝ) (same : v = w) (hq : q = 0) :
    |(q - p) - (v - w)| = |p| := by simp [same, hq]

theorem lowerFromForm {T S Q x y : ℝ}
    (hx : x ≤ |S - y|) (hform : |S - y| ≤ Q*T) (hp : 0 < Q) :
    x / Q ≤ T := (div_le_iff₀ hp).2 (by linarith)

/-- Absolute-value domination of a family of Hilbert matrix blocks. -/
theorem weightedSchur {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℝ) (r : ι → ℝ) (s : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) (B : ℝ)
    (pos : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ j ∈ J, 0 < s j)
    (row : ∀ i ∈ I, ∑ j ∈ J, A i j * (s j / r i) ≤ B)
    (col : ∀ j ∈ J, ∑ i ∈ I, A i j * (r i / s j) ≤ B) :
    2 * (∑ i ∈ I, ∑ j ∈ J, A i j * x i * y j) ≤
      B * (∑ i ∈ I, x i ^ 2) + B * (∑ j ∈ J, y j ^ 2) := by
  have ht (i : ι) (hi : i ∈ I) (j : κ) (hj : j ∈ J) :
      2 * (A i j * x i * y j) ≤ A i j * (s j / r i) * x i ^ 2 +
        A i j * (r i / s j) * y j ^ 2 := by
    have h := mul_nonneg (pos i hi j hj) (sq_nonneg (s j * x i - r i * y j))
    have a := hr i hi
    have b := hs j hj
    field_simp
    linarith only [h]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, (A i j * (s j / r i) * x i ^ 2 +
        A i j * (r i / s j) * y j ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (ht i hi)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      apply add_le_add
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (row i hi) (sq_nonneg _)
      · rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (col j hj) (sq_nonneg _)

/-- Absorption of the lower left corner after removing the first multiple. -/
theorem outerScale (L r e : ℝ) (hr : 0 < r) (he : 0 < e) :
    L / r * Real.exp (-(e*L)/2) ≤ 2 / (e*r) := by
  rw [show -(e*L)/2 = -(e*L/2) by ring, Real.exp_neg]
  have ht : e*L/2 ≤ Real.exp (e*L/2) := by linarith [Real.add_one_le_exp (e*L/2)]
  have hx := Real.exp_pos (e*L/2)
  field_simp
  rw [mul_comm e L] at ht
  linarith

theorem stripThreshold (d u t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    4*t*(1-t)*u^2 ≤ d^2 ↔ u^2-d^2 ≤ ((1-2*t)*u)^2 ∧ 0 ≤ t ∧ t ≤ 1/2 := by
  constructor
  · intro h
    exact ⟨by linarith,ht,ht'⟩
  · rintro ⟨h,_,_⟩
    linarith

theorem guaranteedWidth (d u t : ℝ) (h : 4*t*u^2 ≤ d^2) :
    4*t*(1-t)*u^2 ≤ d^2 := by
  linarith only [h, sq_nonneg (t*u)]

theorem widthObstruction (d u v t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h : 4*t*(1-t)*u^2 ≤ d^2) (lo : v^2 ≤ u^2) :
    2*t*v^2 ≤ d^2 := by
  have e := mul_nonneg (mul_nonneg ht (show 0 ≤ 1-2*t by linarith)) (sq_nonneg u)
  linarith only [h,e,mul_le_mul_of_nonneg_left lo ht]

/-- Minimum of exp(D e)/e by the exponential tangent inequality. -/
theorem optimum (D e : ℝ) (he : 0 < e) :
    D * Real.exp 1 ≤ Real.exp (D*e) / e := by
  rw [le_div_iff₀ he]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (D*e-1)) (Real.exp_pos 1).le
  rw [← Real.exp_add, show (1:ℝ)+(D*e-1) = D*e by ring] at h
  linarith

end LiLiuMultiMod
#print axioms LiLiuMultiMod.multiplierAtThree
#print axioms LiLiuMultiMod.powerPair
#print axioms LiLiuMultiMod.plateau
#print axioms LiLiuMultiMod.lowerFromForm
#print axioms LiLiuMultiMod.weightedSchur
#print axioms LiLiuMultiMod.outerScale
#print axioms LiLiuMultiMod.stripThreshold
#print axioms LiLiuMultiMod.guaranteedWidth
#print axioms LiLiuMultiMod.widthObstruction
#print axioms LiLiuMultiMod.optimum
