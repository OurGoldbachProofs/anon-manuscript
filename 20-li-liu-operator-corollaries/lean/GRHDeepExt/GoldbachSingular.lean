module

/- Uses the finite arithmetic identities in GRHApplications.SingularArithmetic,
   SingularRankin and GRHDeep.BinaryRankin (Apache-2.0). -/
public import GRHDeep.BinaryRankin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open Finset Filter GRHApplications.Singular GRHDeep.Binary
open scoped Topology

/-- Ramanujan series, cut off by the modulus. -/
def singularCut (m Q : ℕ) : ℝ := ∑ d ∈ Icc 1 Q, gS m d

/-- The zero-index term vanishes. -/
def singularSeries (m : ℕ) : ℝ := ∑' d : ℕ, gS m d

namespace Goldbach

/-- The local majorant at bad primes has bounded mean square. -/
def majorant (m : ℕ) : ℝ := 21 * ∏ p ∈ m.primeFactors, (1 + 2 / Real.sqrt p)

theorem majorant_nonneg (m : ℕ) : 0 ≤ majorant m :=
  mul_nonneg (by norm_num) (prod_nonneg fun _ _ => by positivity)

theorem product_bound {m : ℕ} (hm : 0 < m) (he : Even m) (R : ℕ) :
    ∏ p ∈ primesTo R, localFactor m p ≤ majorant m := by
  let P := (primesTo R).filter (fun p : ℕ => (p:ℤ) ∣ (m:ℤ))
  have hP : P ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp ha).2, Int.natCast_dvd_natCast.mp hb, hm.ne'⟩
  have hB : ∏ p ∈ P, localFactor m p ≤ ∏ p ∈ m.primeFactors, (1 + 2 / Real.sqrt p) := by
    refine le_trans ?_ (prod_le_prod_of_subset_of_one_le₀ hP (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity)))
    refine prod_le_prod₀ (fun _ _ => (factor_pos _ _).le) fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors (hP hp)
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
    rw [factor_at_divisor m p hpr (mem_filter.mp hp).2, add_le_add_iff_left,
      div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) hs, Real.mul_self_sqrt (by positivity)]
    linarith
  rw [← prod_filter_mul_prod_filter_not (primesTo R) (fun p : ℕ => (p:ℤ) ∣ (m:ℤ)),
    mul_comm, majorant]
  exact mul_le_mul (coprime_factors m he.natCast R) hB
    (prod_nonneg fun _ _ => (factor_pos _ _).le) (by norm_num)

theorem primorial_cut (f : ℝ → ℝ) (hf : f 0 = 0) (m : ℕ) {Q R : ℕ} (hr : Q ≤ R) :
    ∑ d ∈ Icc 1 Q, f (gS m d) =
      ∑ d ∈ (∏ p ∈ primesTo R, p).divisors.filter (· ≤ Q), f (gS m d) := by
  symm
  refine sum_subset (fun d hd => ?_) (fun x hx hnot => ?_)
  · obtain ⟨hdiv,hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, hle⟩
  obtain ⟨hx1,hxQ⟩ := mem_Icc.mp hx
  by_contra hne
  apply hnot
  have hsq : Squarefree x := by
    by_contra hns
    apply hne
    rw [gS_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
    simp [hf]
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, prod_primesTo_ne_zero R⟩, hxQ⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  have hpx : p ≤ x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩

theorem primorial_error {m Q R : ℕ} (hm : 0 < m) (he : Even m)
    (hq : 0 < Q) (hr : Q ≤ R) :
    |(∏ p ∈ primesTo R, (1 + gS m p)) - singularCut m Q| ≤ majorant m / Real.sqrt Q := by
  let D := (∏ p ∈ primesTo R, p).divisors
  have hs := sum_filter_add_sum_filter_not D (· ≤ Q) (fun d => gS m d)
  have hQ0 : 0 < Real.sqrt Q := by positivity
  have heq : singularCut m Q = ∑ d ∈ D.filter (· ≤ Q), gS m d := primorial_cut id rfl m hr
  rw [heq, ← euler_sum R _ (isMultiplicative_gS m), ← hs, add_sub_cancel_left]
  calc
    _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), |gS m d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), gSq m d / Real.sqrt Q := by
      refine sum_le_sum fun d hd => ?_
      rw [le_div_iff₀ hQ0]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr
        (le_of_not_ge (mem_filter.mp hd).2))) (abs_nonneg _)
    _ ≤ ∑ d ∈ D, gSq m d / Real.sqrt Q := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => ?_
      show 0 ≤ |gS m d| * Real.sqrt d / Real.sqrt Q
      positivity
    _ ≤ _ := by
      rw [← sum_div, euler_sum R _ (isMultiplicative_gSq m)]
      exact div_le_div_of_nonneg_right (product_bound hm he R) hQ0.le

theorem abs_cut {m : ℕ} (hm : 0 < m) (he : Even m) (Q : ℕ) :
    ∑ d ∈ Icc 1 Q, |gS m d| ≤ majorant m := by
  let D := (∏ p ∈ primesTo Q, p).divisors
  have heq : ∑ d ∈ Icc 1 Q, |gS m d| = ∑ d ∈ D.filter (· ≤ Q), |gS m d| :=
    primorial_cut (fun t => |t|) abs_zero m le_rfl
  rw [heq]
  refine le_trans (b := ∑ d ∈ D, gSq m d) ?_ ?_
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)) (sum_le_sum fun d hd => ?_)
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr
      (by exact_mod_cast Nat.pos_of_mem_divisors hd))
  rw [euler_sum Q _ (isMultiplicative_gSq m)]
  exact product_bound hm he Q

lemma sum_range {f : ℕ → ℝ} (hf : f 0 = 0) (n : ℕ) :
    ∑ d ∈ range (n+1), f d = ∑ d ∈ Icc 1 n, f d := by
  rw [show range (n+1) = insert 0 (Icc 1 n) by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp), hf, zero_add]

end Goldbach
open Goldbach

theorem singular_summable {m : ℕ} (hm : 0 < m) (he : Even m) :
    Summable (fun d => gS m d) := by
  apply summable_norm_iff.mp
  simp only [Real.norm_eq_abs]
  refine summable_of_sum_range_le (c := majorant m) (fun _ => abs_nonneg _) ?_
  rintro (_|n)
  · simpa using majorant_nonneg m
  rw [Goldbach.sum_range (by simp)]
  exact abs_cut hm he n

theorem singular_limit {m : ℕ} (hm : 0 < m) (he : Even m) :
    Tendsto (singularCut m) atTop (𝓝 (singularSeries m)) := by
  apply ((singular_summable hm he).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr'
  exact Eventually.of_forall fun n => Goldbach.sum_range (by simp) n

theorem singular_euler {m : ℕ} (hm : 0 < m) (he : Even m) :
    Tendsto (fun R => ∏ p ∈ primesTo R, (1 + gS m p)) atTop (𝓝 (singularSeries m)) := by
  have hc := singular_limit hm he
  have hz : Tendsto (fun R : ℕ => majorant m / Real.sqrt R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hc.sub hz)
    (by simpa using hc.add hz)
  · filter_upwards [eventually_ge_atTop 1] with R hR
    linarith only [(abs_le.mp (primorial_error hm he hR le_rfl)).1]
  · filter_upwards [eventually_ge_atTop 1] with R hR
    linarith only [(abs_le.mp (primorial_error hm he hR le_rfl)).2]

theorem singular_lower {m : ℕ} (hm : 0 < m) (he : Even m) :
    1 ≤ singularSeries m := by
  refine ge_of_tendsto (singular_euler hm he) ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact euler_lower m he.natCast hR

theorem singular_error {m Q : ℕ} (hm : 0 < m) (he : Even m) (hq : 0 < Q) :
    |singularSeries m - singularCut m Q| ≤ majorant m / Real.sqrt Q := by
  refine le_of_tendsto ((singular_euler hm he).sub_const (singularCut m Q)).abs ?_
  filter_upwards [eventually_ge_atTop Q] with R hR
  exact primorial_error hm he hq hR

end
end GRHDeepExt
