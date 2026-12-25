import AffineShiftedStrip.SeriesEstimates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Singular
open Filter
open scoped Classical

variable {ι : Type*} {q : ℕ} {j : ι → ℕ}

def neutral (Q : ℝ) := if Q = 2 then 1 else baseline Q

theorem neutral_bounds {Q : ℝ} (hQ : 2 ≤ Q) :
    0 < neutral Q ∧ neutral Q ≤ 1 := by
  unfold neutral
  split
  · exact ⟨zero_lt_one, le_rfl⟩
  · exact ⟨base_pos (lt_of_le_of_ne hQ (Ne.symm ‹_›)),(base_range hQ).2⟩

theorem neutral_log (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i) (i : ι) :
    -Real.log (neutral (sizes q j i)) ≤ 3 / (sizes q j i)^2 := by
  have hn := (neutral_bounds (sizes_ge hq hj i)).1
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hn)).trans ?_
  by_cases he : sizes q j i = 2
  · norm_num [neutral,he]
  have hi := sizes_three hq hj i he
  let Q := sizes q j i
  have hQ : 3 ≤ Q := hi
  have hm : 0 < Q-1 := by linarith
  have hl : 0 < Q-2 := by linarith
  have hp : 0 < Q := by linarith
  have heq : neutral Q = Q*(Q-2)/(Q-1)^2 := by
    rw [neutral,ite_eq_right he,baseline]
    field_simp
    ring
  change (neutral Q)⁻¹ - 1 ≤ 3 / Q^2
  rw [heq, inv_div]
  field_simp
  linarith

theorem summable_places (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i)
    (hs : ∀ s, CountBound q j s) :
    Summable (fun i => -Real.log (neutral (sizes q j i))) := by
  refine summable_of_sum_le (c := 6) (fun i => ?_) (fun s => ?_)
  · have h := neutral_bounds (sizes_ge hq hj i)
    exact neg_nonneg.mpr (Real.log_nonpos h.1.le h.2)
  let t := Icc 1 (s.sup j)
  have hm (i : ι) (hi : i ∈ s) : j i ∈ t := mem_Icc.mpr ⟨hj i,le_sup hi⟩
  refine (sum_le_sum (fun i _ => neutral_log hq hj i)).trans ?_
  rw [← sum_fiberwise_of_maps_to hm (fun i => 3 / (sizes q j i)^2)]
  calc
    _ ≤ ∑ n ∈ t, 3 * (1/2:ℝ)^n := by
      apply sum_le_sum
      intro n hn
      have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
      have hp : (0:ℝ) < q := by linarith
      have hcount : ((s.filter (fun i => j i = n)).card : ℝ) ≤ (q:ℝ)^n := by
        have hc := hs s n
        have hn' := (mem_Icc.mp hn).1
        exact_mod_cast (Nat.le_mul_of_pos_right _ hn').trans hc
      have hpow : (2:ℝ)^n ≤ (q:ℝ)^n := pow_le_pow_left₀ (by norm_num) hq' _
      unfold sizes
      rw [sum_congr (s₂ := s.filter fun i => j i = n) rfl (fun i hi => congrArg (fun d : ℕ => 3 / ((q:ℝ)^d)^2)
        (mem_filter.mp hi).2),sum_const,nsmul_eq_mul,div_pow,one_pow,mul_one_div]
      refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
      field_simp
      linarith
    _ ≤ 6 := by
      rw [← mul_sum]
      have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).sum_le_tsum t (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hg
      norm_num at hg
      linarith

def constantInf (Q : ι → ℝ) := ∏' i, neutral (Q i)

theorem baseline_converges (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i)
    (hs : ∀ s, CountBound q j s) :
    HasProd (fun i => neutral (sizes q j i)) (constantInf (sizes q j)) ∧
      0 < constantInf (sizes q j) := by
  have hs' := (summable_places hq hj hs).neg
  simp only [neg_neg] at hs'
  have he := Real.hasProd_of_hasSum_log (f := fun i => neutral (sizes q j i))
    (fun i => (neutral_bounds (sizes_ge hq hj i)).1) hs'.hasSum
  exact ⟨he.multipliable.hasProd,by rw [constantInf,he.tprod_eq]; exact Real.exp_pos _⟩

def limitS (Q : ι → ℝ) (c x : ι → Prop) := ∏' i, factor (Q i) (c i) (x i)

def tail (Q : ι → ℝ) (s : Finset ι) :=
  constantInf Q / primeConstant (fun i : s => Q i)

theorem infinite_table (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (hc : HasProd (fun i => neutral (Q i)) (constantInf Q)) (s : Finset ι)
    (c x : ι → Prop) (hs : ∀ i ∉ s, Q i ≠ 2 ∧ ¬c i ∧ ¬x i) :
    HasProd (fun i => factor (Q i) (c i) (x i))
      (tail Q s * S (fun i : s => Q i) (fun i => c i) (fun i => x i)) := by
  let f := fun i => factor (Q i) (c i) (x i) / neutral (Q i)
  have he (i : ι) (hi : i ∉ s) : f i = 1 := by
    obtain ⟨hn,hc',hx⟩ := hs i hi
    have hp := base_pos (lt_of_le_of_ne (hQ i) (Ne.symm hn))
    simp [f,neutral,factor,hn,hc',hx,hp.ne']
  have hp : HasProd f (∏ i ∈ s, f i) := hasProd_prod_of_ne_finset_one he
  have hx := hc.mul hp
  have he' : (fun i => neutral (Q i) * f i) = fun i => factor (Q i) (c i) (x i) :=
    funext fun i => mul_div_cancel₀ _ (neutral_bounds (hQ i)).1.ne'
  rw [he',← prod_attach s f] at hx
  unfold f at hx
  rw [prod_div_distrib] at hx
  convert hx using 1
  unfold tail S primeConstant neutral
  rw [div_mul_eq_mul_div,mul_div_assoc]
  rfl

theorem tail_interval (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (hc : HasProd (fun i => neutral (Q i)) (constantInf Q))
    (hp : 0 < constantInf Q) (s : Finset ι) :
    0 < tail Q s ∧ tail Q s ≤ 1 := by
  have hpos := constant_pos (fun i : s => Q i) (fun i => hQ i)
  refine ⟨div_pos hp hpos, (div_le_one hpos).mpr ?_⟩
  apply le_of_tendsto hc
  filter_upwards [eventually_ge_atTop s] with t ht
  change ∏ i ∈ t, neutral (Q i) ≤ ∏ i ∈ s.attach, neutral (Q i)
  rw [prod_attach s (fun i => neutral (Q i))]
  exact prod_le_prod_of_subset_of_le_one₀ ht
    (fun i _ => (neutral_bounds (hQ i)).1.le) (fun i _ _ => (neutral_bounds (hQ i)).2)

theorem limit_admissible (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (hc : HasProd (fun i => neutral (Q i)) (constantInf Q)) (s : Finset ι)
    (h : ι → Prop) (hs : ∀ i ∉ s, Q i ≠ 2 ∧ ¬h i) :
    limitS Q (fun _ => False) h =
      if missing (fun i : s => Q i) (fun i => h i) = 0 then
        tail Q s * B (fun i : s => Q i) (fun i => h i) else 0 := by
  have he := (infinite_table Q hQ hc s (fun _ => False) h
    (fun i hi => ⟨(hs i hi).1,id,(hs i hi).2⟩)).tprod_eq
  rw [limitS,he]
  change tail Q s * ordinary _ _ = _
  rw [admissibility (fun i : s => Q i) (fun i => hQ i)]
  split <;> simp

end Singular
end AffineShiftedStrip
