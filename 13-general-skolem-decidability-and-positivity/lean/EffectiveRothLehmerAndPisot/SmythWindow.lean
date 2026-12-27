module

public import EffectiveRothLehmerAndPisot.SmythEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open PowerSeries
open scoped ComplexConjugate


def smRe (f : PowerSeries ℂ) (n : ℕ) : ℝ := (coeff n f).re

lemma smWindow {i j : ℕ} (hi : 0 < i) (hj : i < j) (u : PowerSeries ℂ) :
    ∑ a ∈ ({0, i, j, i+j} : Finset ℕ), Complex.normSq (coeff a u) =
      Complex.normSq (coeff 0 u) + Complex.normSq (coeff i u) +
      Complex.normSq (coeff j u) + Complex.normSq (coeff (i+j) u) := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  ring

lemma smEnergy_window {i j : ℕ} (hi : 0 < i) (hj : i < j) (u : PowerSeries ℂ) :
    smRe u 0 ^ 2 + smRe u i ^ 2 + smRe u j ^ 2 + smRe u (i+j) ^ 2 ≤ smEnergy (i+j) u := by
  have sub : ({0, i, j, i+j} : Finset ℕ) ⊆ Finset.range (i+j+1) := by
    simp only [Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun a ↦ Complex.normSq (coeff a u)) (fun _ _ _ ↦ Complex.normSq_nonneg _))
  rw [smWindow hi hj]
  have hs (k : ℕ) : smRe u k ^ 2 ≤ Complex.normSq (coeff k u) := by
    rw [smRe, Complex.normSq_apply, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  exact add_le_add (add_le_add (add_le_add (hs _) (hs _)) (hs _)) (hs _)

def smVec (i j : ℕ) (b c d : ℝ) : PowerSeries ℂ :=
  1 + C (b : ℂ) * X ^ i + C (c : ℂ) * X ^ j + C (d : ℂ) * X ^ (i+j)

lemma smVec_energy {i j : ℕ} (hi : 0 < i) (hj : i < j) (b c d : ℝ) :
    smEnergy (i+j) (smVec i j b c d) = 1 + b^2 + c^2 + d^2 := by
  have sub : ({0, i, j, i+j} : Finset ℕ) ⊆ Finset.range (i+j+1) := by
    simp only [Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    omega
  unfold smEnergy
  rw [← Finset.sum_subset sub, smWindow hi hj]
  · simp [smVec, coeff_one, coeff_C_mul, coeff_X_pow, hi.ne', hj.ne, hj.ne',
      show j ≠ 0 by omega, sq]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp [smVec, coeff_one, coeff_C_mul, coeff_X_pow, show k ≠ 0 by omega, show k ≠ i by omega,
      show k ≠ j by omega, show k ≠ i+j by omega]

lemma smRe_vec (i j k : ℕ) (b c d : ℝ) (f : PowerSeries ℂ) :
    smRe (f * smVec i j b c d) k = smRe f k +
      b * (if i ≤ k then smRe f (k-i) else 0) +
      c * (if j ≤ k then smRe f (k-j) else 0) +
      d * (if i+j ≤ k then smRe f (k-(i+j)) else 0) := by
  unfold smVec
  rw [mul_add, mul_add, mul_add, mul_one, mul_left_comm f (C _), mul_left_comm f (C _),
    mul_left_comm f (C _)]
  simp only [smRe, map_add, coeff_C_mul, coeff_mul_X_pow', Complex.add_re]
  split_ifs <;> simp

lemma smWindow_bound {M : ℝ} {f : PowerSeries ℂ} (hf : SmBound M f) (hf0 : smRe f 0 = 1)
    {i j : ℕ} (hi : 0 < i) (hj : i < j) (b c d : ℝ) :
    1 + (smRe f i + b)^2 + (smRe f j + b * smRe f (j-i) + c)^2 +
      (smRe f (i+j) + b * smRe f j + c * smRe f i + d)^2 ≤ M^2 * (1 + b^2 + c^2 + d^2) := by
  have h := (smEnergy_window hi hj (f * smVec i j b c d)).trans (hf _ _)
  simpa [smVec_energy hi hj, smRe_vec, hf0, hi.ne', (hi.trans hj).ne', hj.not_ge,
    hj.le, show i+j ≠ 0 by omega, show ¬ i+j ≤ i by omega, show ¬ i+j ≤ j by omega] using h

lemma smTriple {M : ℝ} {f : PowerSeries ℂ} (hf : SmBound M f) (hf0 : smRe f 0 = 1)
    {k : ℕ} (hk : 0 < k) (b c : ℝ) :
    1 + (smRe f k + b)^2 + (smRe f (k+k) + b * smRe f k + c)^2 ≤ M^2 * (1 + b^2 + c^2) := by
  have h := smWindow_bound hf hf0 hk (show k < k+k by omega) b c 0
  simp only [Nat.add_sub_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

#print axioms smWindow
#print axioms smEnergy_window
#print axioms smVec_energy
#print axioms smRe_vec
#print axioms smWindow_bound
#print axioms smTriple

end
end EffectiveRothLehmerAndPisot
