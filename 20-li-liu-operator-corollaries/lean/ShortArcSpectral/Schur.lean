module
public import Atoms

@[expose] public section
namespace ShortArcSpectral

theorem right_distribute {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b : ℝ) :
    (∑ i ∈ s, f i)*b = ∑ i ∈ s, f i*b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, ih]

/-- Finite positive Schur estimate on the retained rows. -/
theorem schur {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ) (f : ι → ℝ)
    {R : ℝ} (sym : ∀ i j, K i j = K j i)
    (pos : ∀ i j, 0 ≤ K i j) (row : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ R) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * (f i * f j) ≤ (∑ i ∈ s, f i ^ 2) * R := by
  let U := fun i j => K i j * f i^2
  have hu : ∑ i ∈ s, ∑ j ∈ s, U i j ≤ (∑ i ∈ s, f i^2)*R := by
    rw [right_distribute]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [U]
    rw [← right_distribute, mul_comm]
    exact mul_le_mul_of_nonneg_left (row i hi) (sq_nonneg _)
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, K i j * (f i*f j)*2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (U i j + U j i) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    dsimp only [U]
    rw [sym j i]
    linarith [mul_nonneg (pos i j) (sq_nonneg (f i-f j))]
  simp only [← right_distribute, Finset.sum_add_distrib] at h₁
  have hs : ∑ i ∈ s, ∑ j ∈ s, U j i = ∑ j ∈ s, ∑ i ∈ s, U j i :=
    Finset.sum_comm
  rw [hs] at h₁
  linarith

/-- The integrated high rows are paid from the same original mass. -/
theorem discard {ι : Type*} (s : Finset ι) (W μ : ι → ℝ)
    {v C : ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i) (hw : ∀ i ∈ s, v ≤ W i)
    (mass : ∑ i ∈ s, μ i * W i ≤ C) : (∑ i ∈ s, μ i) * v ≤ C := by
  rw [right_distribute]
  exact le_trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hw i hi) (hμ i hi)) mass

/-- Norm-square form of the dual estimate for a sorted initial segment. -/
theorem rearrange {m y B : ℝ} (hy : 0 ≤ y) (hm : 0 ≤ m)
    (h : m*y ≤ B) : m^2*y^2 ≤ B^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hm hy) h 2

#print axioms right_distribute
#print axioms schur
#print axioms discard
#print axioms rearrange
end ShortArcSpectral
