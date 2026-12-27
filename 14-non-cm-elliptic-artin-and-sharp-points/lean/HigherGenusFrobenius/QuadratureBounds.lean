import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.QuadratureBounds

noncomputable def fejer (n : ℕ) (t : ℝ) : ℝ :=
  ((∑ k ∈ Finset.range (n+1), Real.cos (k*t))^2 +
   (∑ k ∈ Finset.range (n+1), Real.sin (k*t))^2) / (n+1)

theorem fejer_positive (n : ℕ) (t : ℝ) : 0 ≤ fejer n t := by
  unfold fejer
  positivity

theorem fejer_peak (n : ℕ) : fejer n 0 = (n:ℝ)+1 := by
  simp [fejer]
  field_simp

theorem fejer_cosine (n : ℕ) (t : ℝ) :
    fejer n t * (n+1) =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), Real.cos ((i:ℝ)*t-j*t) := by
  unfold fejer
  rw [div_mul_cancel₀ _ (by positivity), sq, sq]
  simp only [Real.cos_sub, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]

noncomputable def jackson (n : ℕ) (t : ℝ) :=
  3*((n:ℝ)+1)*fejer n t ^ 2 / (2*((n:ℝ)+1)^2 + 1)

theorem jackson_positive (n : ℕ) (t : ℝ) : 0 ≤ jackson n t := by
  unfold jackson
  positivity

theorem jackson_mass (m : ℕ) :
    3 * (m^2 + 2 * ∑ i ∈ Finset.range m, i^2) = m*(2*m^2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    nlinarith only [ih]

/-- The degree two Fejer approximant sampled at a jump. -/
theorem rational_window (x : ℝ) :
    0 ≤ (x+1)^2/3 ∧ (x+1)^2/3 = (2+2*x+(x^2-1))/3 := by
  exact ⟨by positivity, by ring⟩

theorem triangular_identity (a b c : ℝ) :
    2*c*((a-b)/2) = c*a - c*b := by ring

theorem upper_transfer {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (f w : ι → ℝ) (χ : κ → ι → ℝ) (c main err : κ → ℝ) (M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (maj : ∀ i ∈ s, f i ≤ ∑ j ∈ t, c j * χ j i)
    (est : ∀ j ∈ t, |(∑ i ∈ s, w i * χ j i) - main j| ≤ err j)
    (mass : (∑ j ∈ t, c j * main j) ≤ M) :
    (∑ i ∈ s, w i * f i) ≤ M + ∑ j ∈ t, |c j| * err j := by
  calc
    _ ≤ ∑ i ∈ s, w i * ∑ j ∈ t, c j * χ j i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (maj i hi) (hw i hi)
    _ = ∑ j ∈ t, c j * ∑ i ∈ s, w i * χ j i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    _ ≤ (∑ j ∈ t, c j * main j) + ∑ j ∈ t, |c j| * err j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have h := mul_le_mul_of_nonneg_left (est j hj) (abs_nonneg (c j))
      rw [← abs_mul, mul_sub] at h
      linarith only [(abs_le.mp h).2]
    _ ≤ _ := add_le_add_left mass _

theorem selberg_discrepancy (C N μ lo hi δ B : ℝ)
    (hl : lo ≤ C) (hu : C ≤ hi)
    (lm : N*(μ-δ)-B ≤ lo) (hm : hi ≤ N*(μ+δ)+B) :
    |C - N*μ| ≤ N*δ+B := by
  rw [abs_le]
  constructor <;> nlinarith only [hl,hu,lm,hm]

theorem first_event {ι : Type} (s : Finset ι) (P : ι → Prop)
    (w : ι → ℝ) (minor : ι → ℝ) (h : ∀ i ∈ s, ¬ P i → minor i ≤ 0)
    (hw : ∀ i ∈ s, 0 ≤ w i) (pos : 0 < ∑ i ∈ s, w i * minor i) :
    ∃ i ∈ s, P i := by
  by_contra! hf
  exact pos.not_ge (Finset.sum_nonpos fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (hw i hi) (h i hi (hf i hi)))

theorem sign_minor (x : ℝ) (hx : -2 ≤ x) (hu : x ≤ 2) :
    (x ≤ 0 → (x^2+2*x)/8 ≤ 0) ∧ (x^2+2*x)/8 ≤ 1 := by
  constructor
  · intro h
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ x+2 by linarith)]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x+4 by linarith)
      (show x-2 ≤ 0 by linarith)]

theorem paired_kernel (u v : ℝ) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) :
    0 ≤ (1-u^2)*(1-v^2) ∧ (1-u^2)*(1-v^2) ≤ 1 := by
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  nlinarith only [sq_nonneg u, mul_nonneg (sq_nonneg v) (show 0 ≤ 1-u^2 by linarith)]

end HigherGenusFrobenius.QuadratureBounds
