import AlgebraicLifting.HStar.ExampleCrossCount

/-! The usual cross-polytope, from its vertices to the binomial numerator. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar

open Ehrhart MixedVolume Finset Polynomial

namespace Cross

variable {m t : ℕ}

theorem convex (m : ℕ) : Convex ℝ (crossBall m) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, |a * x i + b * y i| ≤ 1
  calc
    _ ≤ ∑ i, (|a * x i| + |b * y i|) := sum_le_sum (fun _ _ => abs_add_le _ _)
    _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by
      simp only [sum_add_distrib,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,mul_sum]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by simpa using hab

theorem full (m : ℕ) : dim (crossBall m) = m := by
  have hc : Continuous (fun x : Fin m → ℝ => ∑ i, |x i|) := by fun_prop
  have hi : (interior (crossBall m)).Nonempty := by
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
      (x := 0) (show (∑ i : Fin m, |(0 : Fin m → ℝ) i|) < 1 by simp))
      (fun x hx => le_of_lt (show ∑ i, |x i| < 1 from hx))
  exact (full_dim (convex m) hi).trans (Fintype.card_fin _)

def axis (i : Fin m) : Fin m → ℝ := Pi.single i 1

theorem vertices {m : ℕ} [NeZero m] :
    crossBall m = convexHull ℝ (Set.range (axis (m := m)) ∪ Set.range (fun i => -axis i)) := by
  let S := Set.range (axis (m := m)) ∪ Set.range (fun i => -axis i)
  have hp (i : Fin m) : axis i ∈ convexHull ℝ S :=
    subset_convexHull _ _ (Or.inl (Set.mem_range_self i))
  have hn (i : Fin m) : -axis i ∈ convexHull ℝ S :=
    subset_convexHull _ _ (Or.inr (Set.mem_range_self i))
  have h0 : (0 : Fin m → ℝ) ∈ convexHull ℝ S := by
    have h := convex_convexHull ℝ S (hp 0) (hn 0)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa using h
  apply Set.Subset.antisymm
  · intro x hx
    let v (i : Fin m) := if 0 ≤ x i then axis i else -axis i
    let w (k : Option (Fin m)) := k.elim (1 - ∑ i, |x i|) (fun i => |x i|)
    let z (k : Option (Fin m)) := k.elim 0 v
    have hv (i : Fin m) : |x i| • v i = Pi.single i (x i) := by
      funext j
      by_cases h : j = i
      · subst j
        by_cases h : 0 ≤ x i
        · simp [v,axis,h,abs_of_nonneg]
        simp [v,axis,h,abs_of_neg (not_le.mp h)]
      simp [v,axis,Pi.single_eq_of_ne h,ite_apply]
    change x ∈ convexHull ℝ S
    rw [← (convex_convexHull ℝ S).convexHull_eq]
    apply mem_convexHull_of_exists_fintype w z
    · rintro (_|i)
      · exact sub_nonneg.mpr hx
      exact abs_nonneg _
    · simp [Fintype.sum_option,w]
    · rintro (_|i)
      · exact h0
      change v i ∈ _
      unfold v
      split_ifs
      · exact hp i
      exact hn i
    simp only [Fintype.sum_option,w,z,Option.elim_none,Option.elim_some,smul_zero,zero_add,hv]
    funext i
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  apply convexHull_min _ (convex m)
  rintro x (⟨i,rfl⟩|⟨i,rfl⟩) <;> simp [crossBall,axis,Pi.single_apply,apply_ite abs]

theorem conventional {m : ℕ} [NeZero m] :
    cross (0 : Fin m → ℤ) (fun i => Pi.single i 1) = crossBall m := by
  rw [vertices]
  delta cross
  have h (i : Fin m) : embedZ (Pi.single i 1) = axis i := by
    ext j
    by_cases h : j = i
    · subst j; simp [embedGrid,axis]
    simp [embedGrid,axis,Pi.single_eq_of_ne h]
  have hn (i : Fin m) : embedZ (-Pi.single i 1) = -axis i := by
    rw [← h]
    ext j
    simp [embedGrid]
  simp only [zero_add,zero_sub,h,hn]

theorem step (m : ℕ) :
    series (crossBall (m+1)) * (1 - PowerSeries.X) =
      series (crossBall m) * (1 + PowerSeries.X) := by
  rw [mul_comm,mul_comm (series (crossBall m)),sub_mul,add_mul,one_mul,one_mul]
  ext t
  cases t with
  | zero =>
    have h (n) : count (crossBall n) 0 = 1 := count_zero ⟨_,zero_mem n⟩
    simp [series,h]
  | succ k =>
    rw [map_sub,map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul]
    simp only [series,PowerSeries.coeff_mk,count_step,Nat.cast_add]
    ring

theorem series_eq (m : ℕ) :
    series (crossBall m) * (1 - PowerSeries.X) ^ (m+1) =
      (↑((1+X)^m : ℝ[X]) : PowerSeries ℝ) := by
  induction m with
  | zero =>
    have h (n : ℕ) : count (crossBall 0) n = 1 := by
      rw [count_eq]
      simp [Points]
    rw [pow_zero,Polynomial.coe_one,pow_one,mul_comm,sub_mul,one_mul]
    ext k
    cases k with
    | zero => simp [series,h]
    | succ k => rw [map_sub,PowerSeries.coeff_succ_X_mul]; simp [series,h]
  | succ m ih =>
    rw [pow_succ' _ (m+1),← mul_assoc,step,mul_right_comm,ih,pow_succ _ m,
      Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X]

end Cross

theorem cross_hStar (m : ℕ) : hStar (crossBall m) = (1+X)^m := by
  apply identify (Cross.full m) (Cross.series_eq m)
  rw [add_comm,natDegree_pow,← C_1,natDegree_X_add_C,mul_one]

theorem cross_coeff {m : ℕ} [NeZero m] (i : ℕ) :
    (hStar (cross (0 : Fin m → ℤ) (fun j => Pi.single j 1))).coeff i = (m.choose i : ℝ) := by
  rw [Cross.conventional,cross_hStar,coeff_one_add_X_pow]

end AlgebraicLifting.HStar
