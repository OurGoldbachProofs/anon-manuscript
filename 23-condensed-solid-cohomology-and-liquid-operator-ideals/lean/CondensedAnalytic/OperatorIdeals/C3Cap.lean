import CondensedAnalytic.OperatorIdeals.C3Projection

/-! Truncated mass inequalities for countable representations of the identity. -/
noncomputable section
open Module Finset Filter
namespace CondensedAnalytic.OperatorIdeals.C3
variable {n : ℕ}

def price (x y : ℕ → Fin n → ℝ) (k : ℕ) := ∑ i, |y k i| * ‖x k‖

lemma price_nonneg (x y : ℕ → Fin n → ℝ) (k : ℕ) : 0 ≤ price x y k :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)

lemma price_eq (x y : ℕ → Fin n → ℝ) (k : ℕ) :
    price x y k = ‖x k‖ * ∑ i, |y k i| := by rw [price,← sum_mul,mul_comm]

variable {x y : ℕ → Fin n → ℝ}

theorem score_tail
    (h : ∀ i j, HasSum (fun k => y k i * x k j) (if i = j then 1 else 0))
    (hs : Summable (price x y)) (s : Finset ℕ) {a b c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ p r : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ r →
      1 - p ≤ r * ((1 - p) + Real.sqrt ((n : ℝ)-1) * Real.sqrt (p - p^2)) →
      b ≤ c*p + a*r) :
    n*b ≤ c*s.card + a * ∑' k, if k ∈ s then 0 else price x y k := by
  classical
  let z (k : ℕ) : H n := WithLp.toLp 2 (x k)
  let W := Submodule.span ℝ (s.image z : Set (H n))
  have hW : finrank ℝ W ≤ s.card := (finrank_span_finset_le_card _).trans card_image_le
  let u (i : Fin n) := ∑ k ∈ s, y k i • z k
  have hu (i : Fin n) : u i ∈ W :=
    Submodule.sum_mem _ fun k hk => W.smul_mem _ (Submodule.subset_span
      (mem_image_of_mem _ hk))
  let d (i : Fin n) (k : ℕ) := if k ∈ s then (0 : ℝ) else |y k i| * ‖x k‖
  have hd (i : Fin n) (k : ℕ) : 0 ≤ d i k := by unfold d; split <;> positivity
  have hd' (i : Fin n) : Summable (d i) := by
    apply Summable.of_nonneg_of_le (hd i) _ hs
    intro k
    unfold d
    split
    · exact price_nonneg _ _ _
    exact single_le_sum (f := fun j => |y k j| * ‖x k‖) (fun j _ => by positivity) (mem_univ i)
  have he (i j : Fin n) : |basisVec i j - u i j| ≤ ∑' k, d i k := by
    let v (k : ℕ) := if k ∈ s then y k i * x k j else 0
    have hv : HasSum v (u i j) := by
      have hsum : u i j = ∑ k ∈ s, v k := by
        change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (u i) j = _
        rw [show u i = _ from rfl, map_sum, Finset.sum_apply]
        apply sum_congr rfl
        intro k hk
        simp only [v,hk,↓reduceIte]
        rfl
      rw [hsum]
      exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
    rw [basisVec_eval,← Real.norm_eq_abs]
    refine ((h i j).sub hv).norm_le_of_bounded (hd' i).hasSum fun k => ?_
    by_cases hk : k ∈ s
    · simp [v,d,hk]
    simp only [v,d,hk,↓reduceIte,sub_zero,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm _ _)) (abs_nonneg _)
  have hi (i : Fin n) : b ≤ c * score W i + a * ∑' k, d i k :=
    ht _ _ (score_range W i).1 (score_range W i).2 (tsum_nonneg (hd i))
      (row_score W i _ (hu i) (tsum_nonneg (hd i)) (he i))
  have hf (k : ℕ) : ∑ i, d i k = if k ∈ s then 0 else price x y k := by
    by_cases hk : k ∈ s <;> simp [d,price,hk]
  have ht' := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    score_sum,← mul_sum,← Summable.tsum_finsetSum (fun i _ => hd' i)] at ht'
  simp_rw [hf] at ht'
  exact ht'.trans (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hW) hc) _)

theorem cap
    (h : ∀ i j, HasSum (fun k => y k i * x k j) (if i = j then 1 else 0))
    (hs : Summable (price x y)) {a b c : ℝ} (hc : 0 < c)
    (ht : ∀ p r : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ r →
      1 - p ≤ r * ((1 - p) + Real.sqrt ((n : ℝ)-1) * Real.sqrt (p - p^2)) →
      b ≤ c*p + a*r) :
    n*b ≤ ∑' k, min c (a * price x y k) := by
  have hs' := hs.mul_left a
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (hs'.tendsto_atTop_zero.eventually (gt_mem_nhds hc))
  let s := (range m).filter fun k => c ≤ a * price x y k
  have hmem (k : ℕ) : k ∈ s ↔ c ≤ a * price x y k := by
    rw [show s = _ from rfl,mem_filter,mem_range]
    exact and_iff_right_of_imp fun hle => lt_of_not_ge fun hge => (hm k hge).not_ge hle
  let d (k : ℕ) := if k ∈ s then 0 else price x y k
  have hd : Summable d := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs <;>
      unfold d <;> split <;> first | exact le_rfl | exact price_nonneg _ _ _
  have hz : HasSum (fun k => if k ∈ s then c else 0) (c*s.card) := by
    have hc' : c*s.card = ∑ k ∈ s, if k ∈ s then c else 0 := by
      rw [sum_congr rfl (g := fun _ => c) (fun k hk => ite_eq_left hk),
        sum_const,nsmul_eq_mul,mul_comm]
    rw [hc']
    exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  have hf : HasSum (fun k => min c (a * price x y k))
      (c*s.card + a * ∑' k, d k) := by
    refine (hz.add (hd.hasSum.mul_left a)).congr_fun fun k => ?_
    by_cases hk : k ∈ s
    · simp [hk,d,min_eq_left ((hmem k).mp hk)]
    simp [hk,d,min_eq_right (le_of_not_ge (mt (hmem k).mpr hk))]
  rw [hf.tsum_eq]
  exact score_tail h hs s hc.le ht

end CondensedAnalytic.OperatorIdeals.C3
