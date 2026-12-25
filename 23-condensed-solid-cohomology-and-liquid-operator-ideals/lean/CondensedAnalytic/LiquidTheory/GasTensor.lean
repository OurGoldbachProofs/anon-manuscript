import CondensedAnalytic.LiquidTheory.GasSpectrum

/-! Tensor rearrangement with the optimal power. Upper estimates need
only marginal rearrangement inequalities and are invariant under arbitrary
renumbering. The model lower estimate uses a full rectangle. -/
noncomputable section
open Finset
namespace CondensedAnalytic.LiquidTheory.Spectrum
variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q : ℕ → ℝ} {b : ℝ} {n : ℕ}
variable {C E c γ δ : ℝ}

def parallel (γ δ : ℝ) := γ * δ / (γ + δ)

theorem parallel_pos (hg : 0 < γ) (hd : 0 < δ) : 0 < parallel γ δ := by
  unfold parallel
  positivity

theorem parallel_one (γ : ℝ) : parallel γ 1 = γ / (1+γ) := by
  rw [parallel, mul_one, add_comm]

def scale (a γ : ℝ) (n : ℕ) := (n+1 : ℝ) ^ (a / γ)

lemma scale_mul (hg : 0 < γ) (hd : 0 < δ) (n : ℕ) :
    scale (parallel γ δ) γ n * scale (parallel γ δ) δ n = (n : ℝ) + 1 := by
  unfold scale
  rw [← Real.rpow_add (by positivity),
    show parallel γ δ / γ + parallel γ δ / δ = 1 by unfold parallel; field_simp; ring,
    Real.rpow_one]

lemma scale_pow (hg : 0 < γ) (a : ℝ) (n : ℕ) : scale a γ n ^ γ = (n+1 : ℝ) ^ a := by
  rw [scale, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hg.ne']

lemma AtMost.first (h : AtMost x 0 b) (i : ι) : x i ≤ b := by
  by_contra! hi
  have := h {i} (by simpa using hi)
  simp at this

lemma Dominated.stretch_bound (h : Dominated x (stretch C b γ))
    (hC : 0 ≤ C) (hb : 0 < b) (i : ι) : x i ≤ C :=
  (h 0).first i |>.trans (stretch_le hC hb.le _ _)

lemma Dominated.scale_crop (h : Dominated x (stretch C b γ))
    (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ) (a : ℝ) (n : ℕ) :
    ∃ s : Finset ι, (s.card : ℝ) < scale a γ n ∧
      ∀ i, i ∉ s → x i ≤ stretch C b a n := by
  let t := scale a γ n
  have ht : 0 < t := by unfold t scale; positivity
  have he : ⌈t⌉₊ - 1 + 1 = ⌈t⌉₊ := Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr ht)
  obtain ⟨s,hs,hx⟩ := (h (⌈t⌉₊ - 1)).crop
  refine ⟨s,Nat.lt_ceil.mp (by omega : s.card < ⌈t⌉₊),fun i hi => (hx _ hi).trans ?_⟩
  have hm : t ≤ ((⌈t⌉₊ - 1 : ℕ) : ℝ) + 1 := by
    rw [← Nat.cast_add_one, he]
    exact Nat.le_ceil t
  unfold stretch
  rw [← scale_pow hg a n]
  gcongr

theorem tensor_upper (hy : ∀ j, 0 ≤ y j)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hb : 0 < b) (hc : 0 < c)
    (hg : 0 < γ) (hd : 0 < δ)
    (h : Dominated x (stretch C b γ)) (k : Dominated y (stretch E c δ)) :
    Dominated (fun p : ι × κ => x p.1 * y p.2)
      (stretch (C * E) (min b c) (parallel γ δ)) := by
  intro n
  obtain ⟨s,hs,hs'⟩ := h.scale_crop hC hb hg (parallel γ δ) n
  obtain ⟨t,ht,ht'⟩ := k.scale_crop hE hc hd (parallel γ δ) n
  have hst : (s.card : ℝ) * (t.card : ℝ) < (n : ℝ) + 1 := by
    rw [← scale_mul hg hd]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.le (by positivity))
      (mul_lt_mul_of_pos_left ht ((Nat.cast_nonneg _).trans_lt hs))
  apply of_crop (s ×ˢ t)
  · rw [card_product]
    exact Nat.le_of_lt_succ (by exact_mod_cast hst)
  rintro ⟨i,j⟩ hij
  by_cases hi : i ∈ s
  · have hj : j ∉ t := fun hj => hij (mem_product.mpr ⟨hi,hj⟩)
    refine (mul_le_mul (h.stretch_bound hC hb i) (ht' j hj) (hy j) hC).trans ?_
    dsimp only [stretch]
    rw [← mul_assoc]
    gcongr
    exact min_le_right _ _
  · refine (mul_le_mul (hs' i hi) (k.stretch_bound hE hc j) (hy j)
      (stretch_nonneg hC _ _ _)).trans ?_
    dsimp only [stretch]
    rw [mul_right_comm]
    gcongr
    exact min_le_left _ _

theorem Gas.tensor (hy : ∀ j, 0 ≤ y j)
    (h : Gas x) (k : Gas y) : Gas (fun p : ι × κ => x p.1 * y p.2) := by
  obtain ⟨C,b,γ,hC,hb,hg,h⟩ := h
  obtain ⟨E,c,δ,hE,hc,hd,k⟩ := k
  exact ⟨_,_,_,mul_nonneg hC hE,lt_min hb hc,parallel_pos hg hd,
    tensor_upper hy hC hE hb hc hg hd h k⟩

lemma inside_scale {a : ℝ} (ha : 0 < a) (hg : 0 < γ) (hb : 0 < b)
    {i n : ℕ} (hi : i < ⌈scale a γ n⌉₊) :
    stretch 1 (b * 2 ^ γ) a n ≤ stretch 1 b γ i := by
  have h : 1 ≤ scale a γ n := Real.one_le_rpow (by simp) (div_nonneg ha.le hg.le)
  have hm : (i : ℝ)+1 ≤ 2 * scale a γ n := by linarith [Nat.lt_ceil.mp hi]
  unfold stretch
  rw [mul_assoc b, ← scale_pow hg a n, ← Real.mul_rpow (by norm_num)
    (zero_le_one.trans h)]
  gcongr

/-- Lower envelope for every possible majorant of the model product. -/
theorem tensor_lower (hb : 0 < b) (hc : 0 < c) (hg : 0 < γ) (hd : 0 < δ)
    (h : Dominated (fun p : ℕ × ℕ => stretch 1 b γ p.1 * stretch 1 c δ p.2) q) (n : ℕ) :
    stretch 1 (b * 2 ^ γ + c * 2 ^ δ) (parallel γ δ) n ≤ q n := by
  let a := parallel γ δ
  let s := range ⌈scale a γ n⌉₊ ×ˢ range ⌈scale a δ n⌉₊
  have hs : (n : ℝ)+1 ≤ s.card := by
    unfold s
    rw [card_product, card_range, card_range, Nat.cast_mul, ← scale_mul hg hd]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by unfold scale; positivity) (by positivity)
  by_contra! hq
  have he : s.card ≤ n := by
    apply h n
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have ha := parallel_pos hg hd
    refine hq.trans_le ?_
    have hr := mul_le_mul (inside_scale ha hg hb (n := n) (i := i) (mem_range.mp hi))
      (inside_scale ha hd hc (n := n) (i := j) (mem_range.mp hj))
      (stretch_nonneg zero_le_one _ _ _) (stretch_nonneg zero_le_one _ _ _)
    simpa only [stretch, one_mul, add_mul, neg_add, ← Real.exp_add] using hr
  have : n+1 ≤ s.card := by exact_mod_cast hs
  omega

lemma no_faster (hc : 0 < c) (hg : 0 < γ)
    (h : ∀ n, stretch 1 b γ n ≤ stretch C c δ n) : δ ≤ γ := by
  by_contra! hd
  have hsg : 0 < δ - γ := sub_pos.mpr hd
  let m := max 0 ((b + |C|) / c)
  have hm : 0 ≤ m := le_max_left _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (m ^ (δ - γ)⁻¹)
  let z : ℝ := n+1
  have hz : 1 ≤ z := by unfold z; simp
  have hp : 0 < z := by linarith
  have ht : (b + |C|) / c < z ^ (δ - γ) := by
    refine (le_max_right 0 _).trans_lt ?_
    change m < _
    conv_lhs => rw [← Real.rpow_inv_rpow hm hsg.ne']
    exact Real.rpow_lt_rpow (by positivity) (hn.trans (lt_add_one _)) hsg
  have hl : |C| < c * z ^ δ - b * z ^ γ := by
    have hh := (div_lt_iff₀ hc).mp ht
    have ht' : |C| < c * z ^ (δ - γ) - b := by linarith
    calc
      _ ≤ |C| * z ^ γ := le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hz hg.le)
      _ < (c * z ^ (δ - γ) - b) * z ^ γ := mul_lt_mul_of_pos_right ht' (by positivity)
      _ = _ := by rw [sub_mul, mul_assoc, ← Real.rpow_add hp, sub_add_cancel]
  have hu : Real.exp (c * z ^ δ - b * z ^ γ) ≤ C := by
    have h₀ := h n
    unfold stretch at h₀
    rw [one_mul, Real.exp_neg (c * _), ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
      ← Real.exp_add, add_comm, ← sub_eq_add_neg] at h₀
    exact h₀
  linarith [Real.add_one_le_exp (c * z ^ δ - b * z ^ γ), le_abs_self C]

theorem tensor_optimal (hb : 0 < b) (hc : 0 < c) (hg : 0 < γ) (hd : 0 < δ)
    {r a : ℝ} (hr : 0 < r)
    (h : Dominated (fun p : ℕ × ℕ => stretch 1 b γ p.1 * stretch 1 c δ p.2)
      (stretch C r a)) : a ≤ parallel γ δ :=
  no_faster hr (parallel_pos hg hd) (tensor_lower hb hc hg hd h)

end CondensedAnalytic.LiquidTheory.Spectrum
