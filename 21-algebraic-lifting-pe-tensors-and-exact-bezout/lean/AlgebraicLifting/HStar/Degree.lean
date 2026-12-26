import AlgebraicLifting.HStar.Dilation

/-! The exact support of nontrivial dilations and an intrinsic codegree criterion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

variable {t : ℕ}

theorem uniform_zero (ht : 0 < t) (n : ℕ) :
    padded (uniform t ^ n) 0 = 1 := by
  have he : (uniform t).eval 0 = 1 := by
    rw [uniform,eval_finsetSum,sum_eq_single_of_mem 0 (mem_range.mpr ht)]
    · simp
    intro i _ hi
    rw [eval_pow,eval_X,zero_pow hi]
  simp [padded,coeff_zero_eq_eval_zero,he]

theorem uniform_small (ht : 0 < t) (n : ℕ) {j : ℤ} (hj : 0 ≤ j)
    (hb : j ≤ (n : ℤ) * (t-1)) : 1 ≤ padded (uniform t ^ n) j := by
  rw [← uniform_zero ht n]
  exact (uniform_unimodal ht n).2 _ _ hj (by rwa [zero_add])

theorem uniform_outside (ht : 0 < t) (n : ℕ) {j : ℤ}
    (hj : (n : ℤ) * (t-1) < j) : padded (uniform t ^ n) j = 0 := by
  rw [← (uniform_unimodal ht n).1 j,padded,ite_eq_right (by omega)]

theorem uniform_nonnegative (ht : 0 < t) (n : ℕ) (j : ℤ) :
    0 ≤ padded (uniform t ^ n) j := by
  by_cases hj : 0 ≤ j
  · rcases le_or_gt j ((n : ℤ) * (t-1)) with h|h
    · exact zero_le_one.trans (uniform_small ht n hj h)
    rw [uniform_outside ht n h]
  rw [padded,ite_eq_right hj]

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

/-- A single coefficient of the original numerator provides a lower bound
whenever its uniform window covers the sampled index. -/
theorem dilation_summand (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t)
    {i j : ℕ} (hi : i ≤ dim P) (hl : i ≤ j*t) (hr : j*t ≤ (dim P+1)*(t-1)+i) :
    (hStar P).coeff i ≤ (hStar ((t : ℝ) • P)).coeff j := by
  rw [scale_coefficient hp hn ht,weighted_uniform _ (Nat.lt_succ_of_le (degree P))]
  refine le_trans ?_ (single_le_sum (fun k _ =>
    mul_nonneg (stanley hp hn k) (uniform_nonnegative ht (dim P+1) _)) (mem_range.mpr
      (Nat.lt_succ_of_le hi)))
  apply le_mul_of_one_le_right (stanley hp hn i)
  apply uniform_small ht _ (by omega)
  have he : ((↑((dim P+1)*(t-1) : ℕ) : ℤ)) =
      (↑(dim P+1 : ℕ) : ℤ) * ((t : ℤ)-1) := by rw [Int.natCast_mul,Int.natCast_sub ht]; rfl
  rw [← he]
  omega

/-- Every dilation of order at least two has no internal zero coefficients. -/
theorem dilation_positive_iff (hp : IntegralHull P) (hn : P.Nonempty) (ht : 2 ≤ t) (j : ℕ) :
    0 < (hStar ((t : ℝ) • P)).coeff j ↔ j*t ≤ (dim P+1)*(t-1)+(hStar P).natDegree := by
  have ht' : 0 < t := by omega
  have hd := degree P
  constructor
  · intro h
    by_contra! h'
    rw [scale_coefficient hp hn ht',weighted_uniform _ (Nat.lt_succ_of_le hd)] at h
    apply h.ne
    symm
    apply sum_eq_zero
    intro k _
    rcases lt_or_ge (hStar P).natDegree k with hk|hk
    · rw [coeff_eq_zero_of_natDegree_lt hk,zero_mul]
    have he : ((↑((dim P+1)*(t-1) : ℕ) : ℤ)) =
        (↑(dim P+1 : ℕ) : ℤ) * ((t : ℤ)-1) := by rw [Int.natCast_mul,Int.natCast_sub ht']; rfl
    rw [uniform_outside ht' _ (by rw [← he]; omega),mul_zero]
  intro hr
  rcases le_or_gt (hStar P).natDegree (j*t) with hl|hl
  · have hnz : hStar P ≠ 0 := by
      intro hz
      have h := coeff_zero hp hn
      simp [hz] at h
    have hpos := (stanley hp hn (hStar P).natDegree).lt_of_ne
      (by rw [Polynomial.coeff_natDegree]; exact (leadingCoeff_ne_zero.mpr hnz).symm)
    exact hpos.trans_le (dilation_summand hp hn ht' hd hl hr)
  have hm := Nat.le_mul_of_pos_right (dim P+1) (show 0 < t-1 by omega)
  have h := dilation_summand hp hn ht' (Nat.zero_le _) (show 0 ≤ j*t from Nat.zero_le _) (by omega)
  rw [coeff_zero hp hn] at h
  exact one_pos.trans_le h

theorem dilation_degree (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t) :
    (hStar ((t : ℝ) • P)).natDegree =
      ((dim P+1)*(t-1)+(hStar P).natDegree)/t := by
  by_cases ht' : t = 1
  · simp [ht']
  have h (j : ℕ) := (dilation_positive_iff hp hn (show 2 ≤ t by omega) j).trans
    (Nat.le_div_iff_mul_le ht).symm
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro j hj
    exact le_antisymm (not_lt.mp (fun hpos => hj.not_ge ((h j).mp hpos)))
      (stanley (scale_hull hp t) hn.smul_set j)
  exact le_natDegree_of_ne_zero ((h _).mpr le_rfl).ne'

/-- Intrinsic lattice codegree: the first positive dilation with an interior
lattice point has order d+1 minus the degree of the numerator. -/
theorem interior_iff (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t) :
    0 < count (intrinsicInterior ℝ ((t : ℝ) • P)) 1 ↔ dim P + 1 ≤ (hStar P).natDegree + t := by
  let Q := (t : ℝ) • P
  have hq := scale_hull hp t
  have hne : Q.Nonempty := hn.smul_set
  have hd : dim Q = dim P := scale_dim _ (Nat.cast_ne_zero.mpr ht.ne')
  have hc : 0 < count (intrinsicInterior ℝ Q) 1 ↔ dim Q ≤ (hStar Q).natDegree := by
    rw [← Nat.cast_pos (α := ℝ),← coeff_top hq hne]
    constructor
    · exact fun h => le_natDegree_of_ne_zero h.ne'
    intro h
    rw [le_antisymm h (degree Q),Polynomial.coeff_natDegree]
    apply lt_of_le_of_ne
    · rw [← Polynomial.coeff_natDegree]
      exact stanley hq hne _
    exact Ne.symm (leadingCoeff_ne_zero.mpr (fun hz => by
      have he := coeff_zero hq hne
      simp [hz] at he))
  rw [hc,hd,dilation_degree hp hn ht,Nat.le_div_iff_mul_le ht,Nat.mul_sub_left_distrib,
    mul_one,add_mul,one_mul]
  have hm := Nat.le_mul_of_pos_right (dim P) ht
  omega

theorem hibi_by_degree (hp : IntegralHull P) (hn : P.Nonempty) (ht : 0 < t)
    (hb : dim P + 1 ≤ 2*t) (hs : dim P + 1 ≤ (hStar P).natDegree + t)
    {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ dim P - 1) :
    (hStar ((t : ℝ) • P)).coeff 1 ≤ (hStar ((t : ℝ) • P)).coeff i :=
  hibi_dilation hp hn ht hb ((interior_iff hp hn ht).mpr hs) hl hu

end AlgebraicLifting.HStar
