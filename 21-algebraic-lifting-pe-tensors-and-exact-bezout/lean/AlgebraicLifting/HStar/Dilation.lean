import AlgebraicLifting.HStar.Uniform
import AlgebraicLifting.HStar.Lower

/-! Veronese extraction for Ehrhart series and lower bounds for all dilated lattice polytopes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)} {t : ℕ}

omit [Fintype ι] in
theorem scale_hull (hp : IntegralHull P) (t : ℕ) : IntegralHull ((t : ℝ) • P) := by
  obtain ⟨V,hv,rfl⟩ := hp
  let f (z : ι → ℤ) := t • z
  refine ⟨f '' V,hv.image f,?_⟩
  rw [← convexHull_smul,← Set.image_smul,Set.image_image,Set.image_image]
  congr 2
  funext z i
  simp [embedGrid,f,nsmul_eq_mul]

omit [Fintype ι] in
theorem scale_dim (P : Set (ι → ℝ)) {r : ℝ} (hr : r ≠ 0) :
    dim (r • P) = dim P := by
  have he : (r • P) -ᵥ (r • P) = r • (P -ᵥ P) := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨a-b,⟨a,ha,b,hb,rfl⟩,smul_sub _ _ _⟩
    rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨_,Set.smul_mem_smul_set ha,_,Set.smul_mem_smul_set hb,(smul_sub r a b).symm⟩
  rw [dim,dim,vectorSpan_def,vectorSpan_def,he,Submodule.span_smul_eq_of_isUnit _ r
    (isUnit_iff_ne_zero.mpr hr)]

/-- Keep coefficients at multiples of t, beginning with the constant coefficient. -/
def sample (t : ℕ) (F : PowerSeries ℝ) := PowerSeries.mk fun n => PowerSeries.coeff (n*t) F

omit [Fintype ι] in
theorem scale_series (P : Set (ι → ℝ)) (t : ℕ) :
    sample t (series P) = series ((t : ℝ) • P) := by
  ext n
  simp only [sample,series,PowerSeries.coeff_mk,count,Nat.cast_mul,smul_smul]

theorem sample_diff (ht : 0 < t) (F : PowerSeries ℝ) :
    sample t (F * (1 - PowerSeries.X ^ t)) = sample t F * (1 - PowerSeries.X) := by
  rw [mul_sub,mul_one,mul_sub,mul_one]
  ext n
  rw [sample,PowerSeries.coeff_mk,map_sub,map_sub,sample,PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [zero_mul,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_zero_mul_X,
      ite_eq_right (not_le.mpr ht)]
  | succ n =>
    rw [Nat.succ_mul,PowerSeries.coeff_mul_X_pow,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mk]

theorem sample_power (ht : 0 < t) (F : PowerSeries ℝ) (m : ℕ) :
    sample t (F * (1 - PowerSeries.X ^ t) ^ m) =
      sample t F * (1 - PowerSeries.X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,← mul_assoc,sample_diff ht,ih,mul_assoc,← pow_succ]

theorem scale_numerator (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t) :
    sample t ((hStar P * uniform t ^ (dim P + 1) : ℝ[X]) : PowerSeries ℝ) =
      (hStar ((t : ℝ) • P) : PowerSeries ℝ) := by
  have he : (1 - PowerSeries.X) * (uniform t : PowerSeries ℝ) = 1 - PowerSeries.X ^ t := by
    have h := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) (mul_neg_geom_sum X t)
    simpa only [uniform,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,
      Polynomial.coe_X,Polynomial.coe_pow] using h
  rw [Polynomial.coe_mul,Polynomial.coe_pow,← (relative hp hn).closed,mul_assoc,
    ← mul_pow,he,sample_power ht,scale_series,← (relative (scale_hull hp t) hn.smul_set).closed,
    scale_dim P (Nat.cast_ne_zero.mpr ht.ne')]

theorem scale_coefficient (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t) (i : ℕ) :
    (hStar ((t : ℝ) • P)).coeff i =
      (hStar P * uniform t ^ (dim P + 1)).coeff (i*t) := by
  rw [← Polynomial.coeff_coe,← scale_numerator hp hn ht,sample,PowerSeries.coeff_mk,
    Polynomial.coeff_coe]

/-- Every pair of indices lying to the left of the central antidiagonal
of the uniform convolution satisfies the indicated comparison. -/
theorem dilation_rising (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t)
    {i j : ℕ} (hij : i ≤ j) (hm : (i+j)*t ≤ (dim P + 1)*(t-1)) :
    (hStar ((t : ℝ) • P)).coeff i ≤ (hStar ((t : ℝ) • P)).coeff j := by
  rw [scale_coefficient hp hn ht,scale_coefficient hp hn ht]
  rw [add_mul] at hm
  exact weighted_rising (Nat.lt_succ_of_le (degree P)) (stanley hp hn) ht
    (Nat.mul_le_mul_right t hij) hm

theorem dilation_lower (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t)
    {i : ℕ} (hl : 1 ≤ i) (hu : dim P + 1 ≤ (dim P - i)*t) :
    (hStar ((t : ℝ) • P)).coeff 1 ≤ (hStar ((t : ℝ) • P)).coeff i := by
  apply dilation_rising hp hn ht hl
  rw [Nat.sub_mul] at hu
  rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul,add_mul,one_mul]
  omega

/-- The entire Hibi interval for every positive dilation of order at least
half of the homogenized dimension, assuming an interior lattice point. -/
theorem hibi_dilation (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t)
    (hb : dim P + 1 ≤ 2*t) (hi : 0 < count (intrinsicInterior ℝ ((t : ℝ) • P)) 1)
    {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ dim P - 1) :
    (hStar ((t : ℝ) • P)).coeff 1 ≤ (hStar ((t : ℝ) • P)).coeff i := by
  have he := scale_dim P (Nat.cast_ne_zero.mpr ht.ne' : (t : ℝ) ≠ 0)
  rcases hu.eq_or_lt with rfl|hi'
  · rw [← he]
    exact hibi_penultimate (scale_hull hp t) (by omega) hi
  apply dilation_lower hp hn ht hl
  exact hb.trans (Nat.mul_le_mul_right _ (by omega))

/-- Dilation order d+1 already suffices without a separate interior assumption. -/
theorem large_dilation (hp : IntegralHull P) (hn : P.Nonempty) (ht : dim P + 1 ≤ t)
    {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ dim P - 1) :
    (hStar ((t : ℝ) • P)).coeff 1 ≤ (hStar ((t : ℝ) • P)).coeff i :=
  dilation_lower hp hn (by omega) hl (ht.trans (Nat.le_mul_of_pos_left _ (by omega)))

end AlgebraicLifting.HStar
