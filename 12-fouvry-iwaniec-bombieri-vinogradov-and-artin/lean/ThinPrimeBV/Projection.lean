import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.Projection

/-- A row is specified by a modulus, direction, residue vector and line.
Translations along the direction preserve its sum. -/
theorem line_cauchy {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ S.card * ∑ i ∈ S, f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

theorem conserve {ι κ : Type} (S : Finset ι) (T : Finset κ)
    (f : ι → ℝ) (w : κ → ℝ) (tr : κ → ι → ι)
    (hw : ∑ k ∈ T, w k = 1)
    (perm : ∀ k ∈ T, ∑ i ∈ S, f (tr k i) = ∑ i ∈ S, f i) :
    ∑ i ∈ S, ∑ k ∈ T, w k * f (tr k i) = ∑ i ∈ S, f i := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ k ∈ T, w k * ∑ i ∈ S, f i := by
      exact Finset.sum_congr rfl (fun k h => by rw [perm k h])
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

/-- No loss for the length of a line beyond its actual support after averaging. -/
theorem incidence {ι κ : Type} (rows : Finset ι) (support : ι → Finset κ)
    (coeff value : ι → ℝ) (avg : ι → κ → ℝ) (K : ℝ)
    (conservation : ∀ i ∈ rows, value i = ∑ x ∈ support i, avg i x)
    (width : ∀ i ∈ rows, ((support i).card : ℝ) ≤ K) :
    (∑ i ∈ rows, coeff i * value i)^2 ≤
    (∑ i ∈ rows, coeff i^2) * K * ∑ i ∈ rows, ∑ x ∈ support i, (avg i x)^2 := by
  apply (Finset.sum_mul_sq_le_sq_mul_sq rows coeff value).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [conservation i hi]
  exact (line_cauchy _ _).trans (mul_le_mul_of_nonneg_right (width i hi) (by positivity))

/-- Only the retained frequencies use the second energy estimate. -/
theorem spectral_absorption {ι : Type} (S : Finset ι) (f g : ι → ℝ)
    (V D E : ℝ) (split : V ≤ D + ∑ i ∈ S, f i * g i)
    (proj : ∑ i ∈ S, (f i)^2 ≤ E) (orig : ∑ i ∈ S, (g i)^2 ≤ V) :
    V ≤ 2*D+E := by
  have h : ∑ i ∈ S, 2*(f i*g i) ≤ ∑ i ∈ S, ((f i)^2+(g i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (f i-g i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith

/-- A typed finite reduction from the two frequency regions to the original
bilinear sum. The two parameters are the off-disc and on-disc losses. -/
structure Bounds {ι κ ν : Type} (rows : Finset ι) (support : ι → Finset κ)
    (coeff value : ι → ℝ) (avg : ι → κ → ℝ) (freq : Finset ν)
    (f g : ν → ℝ) (K C D E : ℝ) : Prop where
  conservation : ∀ i ∈ rows, value i = ∑ x ∈ support i, avg i x
  width : ∀ i ∈ rows, ((support i).card : ℝ) ≤ K
  size : ∑ i ∈ rows, (coeff i)^2 ≤ C
  split : (∑ i ∈ rows, ∑ x ∈ support i, (avg i x)^2) ≤ D + ∑ j ∈ freq, f j * g j
  projected : ∑ j ∈ freq, (f j)^2 ≤ E
  original : ∑ j ∈ freq, (g j)^2 ≤ ∑ i ∈ rows, ∑ x ∈ support i, (avg i x)^2

theorem reduce {ι κ ν : Type} {rows : Finset ι} {support : ι → Finset κ}
    {coeff value : ι → ℝ} {avg : ι → κ → ℝ} {freq : Finset ν}
    {f g : ν → ℝ} {K C D E : ℝ} (hk : 0 ≤ K)
    (hyp : Bounds rows support coeff value avg freq f g K C D E) :
    (∑ i ∈ rows, coeff i * value i)^2 ≤ C*K*(2*D+E) := by
  have hc : 0 ≤ C := le_trans (by positivity) hyp.size
  apply (incidence rows support coeff value avg K hyp.conservation hyp.width).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right hyp.size hk)
    (spectral_absorption freq f g _ D E hyp.split hyp.projected hyp.original)
    (by positivity) (by positivity)

theorem image_loss (h d B : ℝ) (hh : 0 < h) (hd : 0 < d) (hb : 0 < B) :
    min ((1+B^2/d)/B^2) ((B^2+h)/(h*B^2)) = min (1/h) (1/d) + 1/B^2 := by
  rw [show (1+B^2/d)/B^2 = 1/d+1/B^2 by field_simp; ring,
      show (B^2+h)/(h*B^2) = 1/h+1/B^2 by field_simp, min_comm]
  exact min_add_add_right _ _ _

end ThinPrimeBV.Projection
