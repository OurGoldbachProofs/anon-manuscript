import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import HenonFilter
import HenonLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Henon
open Filter Topology Finset

/-- A ray, starting at the larger coordinate, in logarithmic coordinates.
The degrees may change at every step. The first weight can include the
change of time origin. -/
structure Ray (x d w : ℕ → ℝ) (T : ℝ) : Prop where
  threshold : 0 ≤ T
  above : T < x 0
  degree : ∀ n, 2 ≤ d n
  weight : ∀ n, 0 < w n
  scale : ∀ n, w (n+1) = w n * d n
  step : ∀ n, T < x n → (n = 0 ∨ ∀ j, n = j+1 → x j < x n) →
    x n < x (n+1) ∧ d n * x n - T ≤ x (n+1) ∧ x (n+1) ≤ d n * x n + T

variable {x d w : ℕ → ℝ} {T : ℝ}

theorem growth (r : Ray x d w T) (n : ℕ) :
    T < x n ∧ x n < x (n+1) ∧ d n * x n - T ≤ x (n+1) ∧ x (n+1) ≤ d n * x n + T := by
  induction n with
  | zero => exact ⟨r.above,r.step 0 r.above (.inl rfl)⟩
  | succ n ih =>
    have h := lt_trans ih.1 ih.2.1
    exact ⟨h,r.step _ h (.inr fun j hj => by cases hj; exact ih.2.1)⟩

theorem lower (r : Ray x d w T) : Monotone (fun n => (x n - T) / w n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [div_le_div_iff₀ (r.weight _) (r.weight _), r.scale]
  have ha := (growth r n).2.2.1
  have he := mul_nonneg (sub_nonneg.mpr (r.degree n)) r.threshold
  nlinarith only [mul_nonneg (r.weight n).le (show 0 ≤ x (n+1)-T-d n*(x n-T) by
    nlinarith only [ha,he])]

theorem upper (r : Ray x d w T) : Antitone (fun n => (x n + T) / w n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [div_le_div_iff₀ (r.weight _) (r.weight _), r.scale]
  have ha := (growth r n).2.2.2
  have he := mul_nonneg (sub_nonneg.mpr (r.degree n)) r.threshold
  nlinarith only [mul_nonneg (r.weight n).le (show 0 ≤ d n*(x n+T)-x (n+1)-T by
    nlinarith only [ha,he])]

theorem weightGrowth (r : Ray x d w T) (n : ℕ) : 2^n * w 0 ≤ w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_right_comm, r.scale]
    exact mul_le_mul ih (r.degree n) (by norm_num) (r.weight n).le

theorem limitExists (r : Ray x d w T) :
    ∃ G : ℝ, Tendsto (fun n => x n / w n) atTop (𝓝 G) ∧
      ∀ n, (x n-T) / w n ≤ G ∧ G ≤ (x n+T) / w n := by
  let a := fun n => (x n - T) / w n
  let b := fun n => (x n + T) / w n
  have ha : BddAbove (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact le_trans (div_le_div_of_nonneg_right (show x n - T ≤ x n + T by linarith only [r.threshold]) (r.weight n).le)
      (upper r (Nat.zero_le n))
  have ht : Tendsto (fun n => T / w n) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hp' := hp.mul_const (T / w 0)
    rw [zero_mul] at hp'
    refine squeeze_zero (fun n => div_nonneg r.threshold (r.weight n).le) (fun n => ?_) hp'
    rw [div_pow, one_pow, div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left r.threshold (mul_pos (by positivity) (r.weight _))
      (weightGrowth r n)
  have hlim := (tendsto_atTop_ciSup (lower r) ha).add ht
  rw [add_zero] at hlim
  have h : Tendsto (fun n => x n / w n) atTop (𝓝 (⨆ n, a n)) := by
    simpa only [← add_div, sub_add_cancel] using hlim
  refine ⟨_,h,fun n => ⟨le_ciSup ha n, ?_⟩⟩
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop n] with i hi
  exact le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right r.threshold) (r.weight i).le)
    (upper r hi)

theorem rayHeight (r : Ray x d w T) {G : ℝ}
    (h : Tendsto (fun n => x n / w n) atTop (𝓝 G)) :
    x 0 ≤ T + w 0 * G := by
  obtain ⟨g,hg,hb⟩ := limitExists r
  rw [tendsto_nhds_unique h hg, mul_comm, add_comm, ← sub_le_iff_le_add]
  exact (div_le_iff₀ (r.weight _)).mp (hb 0).1

/-- Forward at i or backward at i-1. The third case of the usual
escape alternative covers a coordinate already inside the box. -/
theorem H1 {X Gp Gm B : ℝ} (hp : 0 ≤ Gp) (hm : 0 ≤ Gm) (hb : 0 ≤ B)
    (escape : T < X → ∃ x d w : ℕ → ℝ, Ray x d w T ∧ X ≤ x 0 ∧ w 0 ≤ B ∧
      (Tendsto (fun n => x n / w n) atTop (𝓝 Gp) ∨
       Tendsto (fun n => x n / w n) atTop (𝓝 Gm))) :
    X ≤ T + B * (Gp + Gm) := by
  by_cases h : T < X
  · obtain ⟨x,d,w,r,hx,hw,ho⟩ := escape h
    rcases ho with ho | ho
    · exact hx.trans ((rayHeight r ho).trans (by nlinarith [mul_nonneg hb hm]))
    · exact hx.trans ((rayHeight r ho).trans (by nlinarith [mul_nonneg hb hp]))
  exact (le_of_not_gt h).trans (le_add_of_nonneg_right (mul_nonneg hb (add_nonneg hp hm)))

theorem window {ι α : Type*} (s : Finset ι) (t : Finset α) (ht : t.Nonempty)
    (h : ι → α → ℝ) (wt bound G : ι → ℝ) (B : ℝ) (hw : ∀ v ∈ s, 0 ≤ wt v)
    (hh : ∀ v ∈ s, ∀ i ∈ t, h v i ≤ bound v + B * G v) :
    ∑ v ∈ s, wt v * t.sup' ht (h v) ≤
      ∑ v ∈ s, wt v * bound v + B * ∑ v ∈ s, wt v * G v := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  rw [mul_left_comm B, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sup'_le _ _ (hh v hv)) (hw v hv)

section
variable {K : Type*} [Field K] (av : AbsoluteValue K ℝ)

theorem derivative (hna : IsNonarchimedean av)
    (D q a : ℕ → K) (g : ℕ → ℝ)
    (h0 : D 0 = 0) (h1 : D 1 = 1)
    (recD : ∀ i, D (i+2) = q i * D (i+1) - a i * D i)
    (hq : ∀ i, av (q i) = g i) (hg : ∀ i, 0 < g i)
    (gap : ∀ i, av (a (i+1)) < g (i+1)*g i) (n : ℕ) :
    av (D (n+1)) = ∏ j ∈ range n, g j := by
  have aux (i : ℕ) : av (D (i+1)) = ∏ j ∈ range i, g j ∧
      av (a i * D i) < av (q i * D (i+1)) := by
    induction i with
    | zero =>
      simp only [h1, h0, av.map_one, range_zero, prod_empty, mul_zero, av.map_zero,
        mul_one, hq, true_and]
      exact hg _
    | succ i ih =>
      have h : av (D (i+2)) = g i * av (D (i+1)) := by
        rw [recD, sub_eq_add_neg, hna.add_eq_left_of_lt av.map_neg
          (show av (-(a i*D i)) < av (q i * D (i+1)) by rw [av.map_neg]; exact ih.2),
          av.map_mul, hq]
      constructor
      · rw [h, ih.1, prod_range_succ, mul_comm]
      · rw [av.map_mul, av.map_mul, h, hq, ← mul_assoc]
        refine mul_lt_mul_of_pos_right (gap i) ?_
        rw [ih.1]
        exact prod_pos fun j _ => hg j
  exact (aux n).1

theorem inverseRadii (hna : IsNonarchimedean av) (D q a : ℕ → K) (r : ℕ → ℝ)
    (h0 : D 0 = 0) (h1 : D 1 = 1)
    (recD : ∀ i, D (i+2) = q i * D (i+1) - a i * D i)
    (hq : ∀ i, av (q i) = (r i)⁻¹) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (ha : ∀ i, av (a i) = 1) (n : ℕ) :
    av (D (n+1)) = ∏ j ∈ range n, (r j)⁻¹ := by
  have gt (i : ℕ) : 1 < (r i)⁻¹ := one_lt_inv₀ (hr i).1 |>.mpr (hr i).2
  apply derivative av hna D q a _ h0 h1 recD hq (fun i => inv_pos.mpr (hr i).1)
  intro i
  rw [ha]
  exact one_lt_mul_of_lt_of_le (gt _) (gt _).le

end

#print axioms growth
#print axioms lower
#print axioms upper
#print axioms weightGrowth
#print axioms limitExists
#print axioms rayHeight
#print axioms H1
#print axioms window
#print axioms derivative
#print axioms inverseRadii

end Henon
