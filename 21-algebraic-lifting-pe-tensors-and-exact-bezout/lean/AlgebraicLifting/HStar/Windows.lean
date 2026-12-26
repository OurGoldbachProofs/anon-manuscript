import AlgebraicLifting.HStar.Degree

/-! Lower bounds for sums of coefficients and for coefficients of large dilates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open MeasureTheory
variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)} {t : ℕ}

/-- Any original coefficients in the support window contribute at least
their total mass, regardless of the shape of the original numerator. -/
theorem window_mass (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t)
    (j : ℕ) (U : Finset ℕ) (h : ∀ i ∈ U, i ≤ j*t ∧ j*t ≤ (dim P+1)*(t-1)+i) :
    ∑ i ∈ U, (hStar P).coeff i ≤ (hStar ((t : ℝ) • P)).coeff j := by
  let s := U ∩ range (dim P + 1)
  have he : ∑ i ∈ s, (hStar P).coeff i = ∑ i ∈ U, (hStar P).coeff i := by
    refine sum_subset inter_subset_left ?_
    intro i hi hi'
    apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (degree P) (by
      by_contra! h'
      exact hi' (mem_inter.mpr ⟨hi,mem_range.mpr (Nat.lt_succ_of_le h')⟩))
  rw [← he,scale_coefficient hp hn ht,weighted_uniform _ (Nat.lt_succ_of_le (degree P))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show s ⊆ range (dim P+1)
    from inter_subset_right) (fun i _ _ => mul_nonneg (stanley hp hn i)
      (uniform_nonnegative ht _ _)))
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hr⟩ := h i (mem_inter.mp hi).1
  apply le_mul_of_one_le_right (stanley hp hn i)
  apply uniform_small ht _ (by omega)
  rw [show (↑(dim P+1 : ℕ) : ℤ) * ((t : ℤ)-1) = ↑((dim P+1)*(t-1) : ℕ) by
    rw [Int.natCast_mul,Int.natCast_sub ht]; rfl]
  omega

/-- The first k+1 coefficients of the dilation dominate the first kt+1
coefficients of the original polynomial. -/
theorem prefix_lower (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t) (k : ℕ) :
    ∑ i ∈ range (k*t+1), (hStar P).coeff i ≤
      ∑ i ∈ range (k+1), (hStar ((t : ℝ) • P)).coeff i := by
  induction k with
  | zero => simp [coeff_zero hp hn,coeff_zero (scale_hull hp t) hn.smul_set]
  | succ k ih =>
    have hk : k*t + 1 ≤ (k+1)*t + 1 := by rw [Nat.succ_mul]; omega
    rw [← sum_range_add_sum_Ico _ hk,sum_range_succ _ (k+1)]
    refine add_le_add ih (window_mass hp hn ht (k+1) _ ?_)
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := mem_Ico.mp hi
    have hm : t-1 ≤ (dim P+1)*(t-1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.succ_mul] at hi₁ ⊢
    omega

theorem monotone_prefix (hp : IntegralHull P) (hn : P.Nonempty) {Q : Set (ι → ℝ)}
    (hq : IntegralHull Q) (h : P ⊆ Q) (hd : dim P = dim Q) (k : ℕ) :
    ∑ i ∈ range (k+1), (hStar P).coeff i ≤ ∑ i ∈ range (k+1), (hStar Q).coeff i :=
  sum_le_sum fun i _ => stanley_monotone hp hq h hn hd i

theorem dilation_mass (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t)
    {j : ℕ} (hj : dim P ≤ j*t) (hu : j*t ≤ (dim P+1)*(t-1)) :
    (hStar P).eval 1 ≤ (hStar ((t : ℝ) • P)).coeff j := by
  rw [← sum_formula P]
  apply window_mass hp hn ht
  intro i hi
  exact ⟨(Nat.le_of_lt_succ (mem_range.mp hi)).trans hj,hu.trans (Nat.le_add_right _ _)⟩

theorem large_dilation_volume (hp : IntegralHull P) (hi : (interior P).Nonempty)
    (ht : dim P+1 ≤ t) {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ dim P) :
    (Fintype.card ι).factorial * volume.real P ≤ (hStar ((t : ℝ) • P)).coeff j := by
  rw [← (ambient hp hi).2]
  apply dilation_mass hp (hi.mono interior_subset) (by omega)
  · exact (show dim P ≤ t by omega).trans (Nat.le_mul_of_pos_left t hj)
  rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
  have := Nat.mul_le_mul_right t hu
  omega

end AlgebraicLifting.HStar
