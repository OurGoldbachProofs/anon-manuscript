import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Transfer comparison of all truncated sums to a comparison of
concave moments. Splitting the integral at the coefficient retains the
sharp constant even below exponent one. -/
noncomputable section
open MeasureTheory Set
namespace CondensedAnalytic.LiquidTheory.Approx
variable {p x : ℝ}

def capKernel (p x t : ℝ) := min x t * t ^ (p - 2)

lemma cap_zero (p : ℝ) : EqOn (capKernel p 0) (fun _ => 0) (Ioi 0) := by
  intro t ht
  simp only [capKernel,min_eq_left (Set.mem_Ioi.mp ht).le,zero_mul]

lemma cap_small (p x : ℝ) :
    EqOn (capKernel p x) (fun t => t ^ (p-1)) (Ioc 0 x) := by
  intro t ht
  rw [capKernel,min_eq_right ht.2,mul_comm,← Real.rpow_add_one ht.1.ne',
    show p-2+1 = p-1 by ring]

lemma cap_large (p x : ℝ) :
    EqOn (capKernel p x) (fun t => x * t ^ (p-2)) (Ioi x) :=
  fun _ ht => by rw [capKernel,min_eq_left (le_of_lt ht)]

theorem cap_integral (hp : 0 < p) (hl : p < 1) (hx : 0 ≤ x) :
    IntegrableOn (capKernel p x) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), capKernel p x t) = x ^ p / (p * (1-p)) := by
  rcases hx.eq_or_lt with e|hx
  · subst x
    constructor
    · exact (integrableOn_zero (μ := volume)).congr_fun (cap_zero p).symm measurableSet_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi (cap_zero p), Real.zero_rpow hp.ne']
    simp
  have hs : -1 < p-1 := by linarith
  have hb : p-2 < -1 := by linarith
  have h₀ : IntegrableOn (capKernel p x) (Ioc 0 x) :=
    ((intervalIntegral.intervalIntegrable_rpow' hs).1).congr_fun
      (cap_small p x).symm measurableSet_Ioc
  have h₁ : IntegrableOn (capKernel p x) (Ioi x) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hb hx).const_mul x)
      (cap_large p x).symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hx.le]
  refine ⟨h₀.union h₁,?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h₀ h₁,
    setIntegral_congr_fun measurableSet_Ioc (cap_small p x),
    setIntegral_congr_fun measurableSet_Ioi (cap_large p x),
    ← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl hs),
    integral_const_mul, integral_Ioi_rpow_of_lt hb hx, sub_add_cancel, Real.zero_rpow hp.ne',
    show p-2+1 = p-1 by ring, Real.rpow_sub_one hx.ne']
  have hne : p - 1 ≠ 0 := sub_ne_zero.mpr hl.ne
  have hne' : 1 - p ≠ 0 := sub_ne_zero.mpr hl.ne'
  field_simp
  ring

theorem cap_transfer {ι κ : Type*} (hp : 0 < p) (hl : p < 1)
    {s : Finset ι} {u : Finset κ} {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ t : ℝ, 0 < t → ∑ i ∈ s, min (a i) t ≤ ∑ j ∈ u, min (b j) t) :
    ∑ i ∈ s, a i ^ p ≤ ∑ j ∈ u, b j ^ p := by
  have hi (i) (_ : i ∈ s) := (cap_integral hp hl (ha i)).1
  have hj (j) (_ : j ∈ u) := (cap_integral hp hl (hb j)).1
  have he : (∫ t in Ioi (0:ℝ), ∑ i ∈ s, capKernel p (a i) t) ≤
      ∫ t in Ioi (0:ℝ), ∑ j ∈ u, capKernel p (b j) t := by
    refine setIntegral_mono_on (integrable_finsetSum _ hi) (integrable_finsetSum _ hj)
      measurableSet_Ioi ?_
    intro t ht
    simp only [capKernel,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h t ht) (Real.rpow_nonneg (le_of_lt ht) _)
  rw [integral_finsetSum _ hi,integral_finsetSum _ hj] at he
  simp_rw [fun i => (cap_integral hp hl (ha i)).2,
    fun j => (cap_integral hp hl (hb j)).2,← Finset.sum_div] at he
  exact (div_le_div_iff_of_pos_right (mul_pos hp (sub_pos.mpr hl))).mp he

end CondensedAnalytic.LiquidTheory.Approx
