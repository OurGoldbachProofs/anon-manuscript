import CondensedAnalytic.LiquidTheory.StackRows

/-! Two normalized atomic distributions. Charge a pair to its first
index when the second mass is no larger. In each direction the total
cost is bounded by one product of the two moment sizes. -/
noncomputable section
open Filter Finset CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.Approx
open scoped Topology
namespace CondensedAnalytic.LiquidTheory.ProductIdeal
variable {p q r a b : ℝ} {u v x y : ℕ → ℝ}

def magnitude (p : ℝ) (u : ℕ → ℝ) := (∑' i, u i ^ p) ^ p⁻¹

def Law (p : ℝ) (u x : ℕ → ℝ) := (∀ i, 0 ≤ x i) ∧ Summable x ∧
  ∑' i, x i ≤ 1 ∧ ∀ i, u i = magnitude p u * (x i)^p⁻¹

lemma magnitude_nn (p : ℝ) (hu : ∀ i, 0 ≤ u i) : 0 ≤ magnitude p u :=
  Real.rpow_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (hu i) _) _

lemma normalized (hp : 0 < p) (hu : ∀ i, 0 ≤ u i) (hs : Moment u p) :
    ∃ x, Law p u x := by
  let M := ∑' i, u i ^ p
  have hn (i) := Real.rpow_nonneg (hu i) p
  have hm : 0 ≤ M := tsum_nonneg hn
  refine ⟨fun i => u i ^ p / M,fun i => div_nonneg (hn i) hm, Summable.div_const hs M,?_,?_⟩
  · rw [tsum_div_const]
    exact div_self_le_one _
  intro i
  have he : M * (u i ^ p / M) = u i ^ p := by
    rcases hm.eq_or_lt with hz|hz
    · have hi : u i ^ p ≤ M := Summable.le_tsum hs i (fun j _ => hn j)
      rw [← hz,zero_mul]
      exact le_antisymm (hn _) (hi.trans_eq hz.symm)
    exact mul_div_cancel₀ _ hz.ne'
  rw [magnitude,← Real.mul_rpow hm (div_nonneg (hn _) hm),he,Real.rpow_rpow_inv (hu _) hp.ne']

lemma sum_of_moment (hp : 0 < p) (hp' : p ≤ 1) (hu : ∀ i, 0 ≤ u i)
    (hs : Moment u p) : Summable u := by
  rcases hp'.eq_or_lt with e|e
  · subst p
    simpa only [Moment,Real.rpow_one] using hs
  exact Mixed.moment_sum hu hp e hs

lemma split_power (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1)
    (he : r⁻¹ = p⁻¹ + q⁻¹ - 1) {s t : ℝ} (ht : 0 ≤ t) (hle : t ≤ s) :
    s^p⁻¹ * t^q⁻¹ ≤ s^r⁻¹ * t := by
  have hs := ht.trans hle
  have hd : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hq).mpr hq')
  have hx (z : ℝ) (hz : 0 ≤ z) : z^q⁻¹ = z^(q⁻¹-1) * z := by
    calc
      z^q⁻¹ = z^(q⁻¹-1 + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add_of_nonneg hz hd zero_le_one,Real.rpow_one]
  rw [hx t ht,← mul_assoc,he,add_sub_assoc,Real.rpow_add_of_nonneg hs (inv_nonneg.mpr hp.le) hd]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht hle hd) (Real.rpow_nonneg hs _)) ht

lemma pair_bound (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1)
    (he : r⁻¹ = p⁻¹ + q⁻¹ - 1) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hx : Law p u x) (hy : Law q v y) (i j : ℕ) (hle : y j ≤ x i) :
    u i * v j ≤ (magnitude p u * magnitude q v * (x i)^r⁻¹) * y j := by
  rw [hx.2.2.2 i,hy.2.2.2 j,mul_mul_mul_comm,
    mul_assoc _ ((x i)^r⁻¹) (y j)]
  exact mul_le_mul_of_nonneg_left (split_power hp hq hq' he (hy.1 _) hle)
    (mul_nonneg (magnitude_nn p hu) (magnitude_nn q hv))

lemma cost (hr : 0 < r) (h : Law p u x) {C : ℝ} (hc : 0 ≤ C) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, v i ≤ C * x i ^ r⁻¹) :
    Moment v r ∧ ∑' i, v i ^ r ≤ C ^ r := by
  have hi (i) : v i ^ r ≤ C ^ r * x i := by
    have le := Real.rpow_le_rpow (hv i) (he i) hr.le
    rwa [Real.mul_rpow hc (Real.rpow_nonneg (h.1 i) _),Real.rpow_inv_rpow (h.1 i) hr.ne'] at le
  have hs := h.2.1.mul_left (C ^ r)
  have ht := Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hv i) _) hi hs
  refine ⟨ht,(ht.tsum_le_tsum hi hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hc _) h.2.2.1

end CondensedAnalytic.LiquidTheory.ProductIdeal
