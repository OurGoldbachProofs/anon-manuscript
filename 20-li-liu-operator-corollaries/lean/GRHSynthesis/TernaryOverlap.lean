module

/- Adapted from GRHCanon.TernaryOverlap (Apache-2.0).
   Adapts GRHDeep.BinaryMass (Apache-2.0). Retain the quadratic
   dependence on displacement from the midpoint of an even target. -/
public import GRHSynthesis.TernaryRankin
public import GRHDeep.BinaryThree

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Ternary
noncomputable section
open Finset GRHPillars GRHDeep.Weighted
open GRHApplications (block coeff exceptions freq_cont)
open scoped ComplexConjugate Classical

theorem centered_square (r : ℕ) (d : ℝ) :
    (∑ j ∈ range r, (2*(j:ℝ)-d)^2) =
      4/3*(r:ℝ)^3 - (2+2*d)*(r:ℝ)^2 + (2/3+2*d+d^2)*r := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih]; push_cast; ring

theorem overlap_point {N m i : ℕ} (hN : 1000 ≤ N) (hl : 6*N-7 ≤ m)
    (hu : m ≤ 8*N) (hi : i ≤ m) :
    ((565:ℝ)*(N:ℝ)^4 - 461/10*(N:ℝ)^2*(2*i-(m:ℝ))^2) / (1600 * (N:ℝ)^4) ≤
      weight N i * weight N (m-i : ℕ) := by
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  let s := (m:ℝ) - 7*N
  let t := 2*i - (m:ℝ)
  have hs : |s| ≤ (101/100)*(N:ℝ) := by
    have hm : (6:ℝ)*N ≤ m + 7 := by exact_mod_cast (show 6*N ≤ m+7 by omega)
    have hm' : (m:ℝ) ≤ 8*N := by exact_mod_cast hu
    unfold s
    rw [abs_le]
    constructor <;> linarith
  have hs' : s^2 ≤ 103/100 * (N:ℝ)^2 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at ha
    linarith only [ha, sq_nonneg (N:ℝ)]
  have he : (weight N i * weight N (m-i : ℕ)) * (1600 * (N:ℝ)^4) =
      (25*(N:ℝ)^2 - s^2)^2 - (50*(N:ℝ)^2 + 2*s^2)*t^2 + t^4 := by
    rw [weight,weight,Nat.cast_sub hi]
    unfold s t
    field_simp
    ring
  rw [div_le_iff₀ (by positivity), he]
  have hb := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2397/100 * (N:ℝ)^2)
    (show 2397/100 * (N:ℝ)^2 ≤ 25*(N:ℝ)^2-s^2 by linarith only [hs']) 2
  change 565*(N:ℝ)^4 - 461/10*(N:ℝ)^2*t^2 ≤ _
  linarith only [hb, sq_nonneg (t^2-3*(N:ℝ)^2), mul_le_mul_of_nonneg_right hs' (sq_nonneg t),
    show 0 ≤ (N:ℝ)^4 by positivity, show 0 ≤ t^4 by positivity,
    show 0 ≤ (N:ℝ)^2*t^2 by positivity]

theorem pairMass_lower {N m : ℕ} (hN : 1000 ≤ N) (hl : 6*N-7 ≤ m) (hu : m ≤ 8*N) :
    (799:ℝ)/1000 * N ≤ pairMass N m := by
  let a := (m - 3*N)/2
  let f := fun i j : ℕ => if i+j = m then weight N i * weight N j else 0
  have h16 : 16 ≤ N := by omega
  have hf (i : ℕ) (hi : i ∈ block N) (j : ℕ) (hj : j ∈ block N) : 0 ≤ f i j := by
    unfold f
    split
    · exact mul_nonneg (weight_mem h16 hi).1 (weight_mem h16 hj).1
    exact le_rfl
  let I := (range (3*N)).image (a+·)
  have hA : 2*a+3*N = m ∨ 2*a+3*N+1 = m := by unfold a; omega
  have hs : I ⊆ block N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp hj
    exact mem_Icc.mpr (by omega)
  let d := (m:ℝ)-2*a
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have hd : d = 3*N ∨ d = 3*N+1 := by
    rcases hA with h|h
    · left; unfold d; rw [← h]; push_cast; ring
    · right; unfold d; rw [← h]; push_cast; ring
  have he : (∑ j ∈ range (3*N), (2*(j:ℝ)-d)^2) ≤ 901/100 * (N:ℝ)^3 := by
    rw [centered_square]
    push_cast
    have h : 1000^2 * (N:ℝ) ≤ (N:ℝ)^3 := by
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hn 2) hn0.le]
    rcases hd with h'|h' <;> rw [h'] <;> linarith only [h,hn0]
  calc
    _ ≤ ∑ j ∈ range (3*N), ((565:ℝ)*(N:ℝ)^4 - 461/10*(N:ℝ)^2*(2*j-d)^2) /
        (1600 * (N:ℝ)^4) := by
      rw [← sum_div,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul, ← mul_sum,
        le_div_iff₀ (by positivity)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (N:ℝ)),
        show 0 ≤ (N:ℝ)^5 by positivity]
    _ ≤ ∑ i ∈ I, ∑ j ∈ block N, f i j := by
      unfold I
      rw [sum_image (by intro x _ y _ h; exact Nat.add_left_cancel h)]
      refine sum_le_sum fun j hj => ?_
      have h' := mem_range.mp hj
      have hi : a+j ∈ I := mem_image.mpr ⟨j,hj,rfl⟩
      have hk : m-(a+j) ∈ block N := mem_Icc.mpr (by omega)
      refine le_trans ?_ (single_le_sum (hf _ (hs hi)) hk)
      unfold f
      rw [ite_eq_left (show a+j+(m-(a+j))=m by omega)]
      refine le_trans ?_ (overlap_point hN hl hu (by omega))
      rw [Nat.cast_add, show 2*((a:ℝ)+j)-m = 2*j-d by unfold d; ring]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => sum_nonneg (hf i hi))

theorem coefficient (N : ℕ) (hN : (10^16)^2 ≤ N) (m : ℕ) (hm : m ∈ exceptions (6*N-7) (8*N)) :
    49/50 * (N:ℝ) ≤ ‖coeff (discrepancy N) m‖ := by
  obtain ⟨hm', he, hn⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
  have hs := singular_explicit N hN m (by omega) hu he
  have hz : coeff (discrepancy N) m =
      coeff (modelSquare N) m - coeff (fun x => primeSum N x ^ 2) m := by
    simp only [discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  rw [hz, coeff_prime_zero hn, sub_zero, coeff_modelSquare]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_ofReal_mul]
  have hpair := pairMass_lower (show 1000 ≤ N by omega) hl hu
  refine le_trans ?_ (mul_le_mul hpair hs (by norm_num) (le_trans (by positivity) hpair))
  linarith only [Nat.cast_nonneg (α := ℝ) N]

end
end GRHSynthesis.Ternary
