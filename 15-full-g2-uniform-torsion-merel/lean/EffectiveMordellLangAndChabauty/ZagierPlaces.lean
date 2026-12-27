module

public import EffectiveMordellLangAndChabauty.ZagierTriangle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open Real NumberField
open scoped goldenRatio

variable {K : Type*} [Field K] [NumberField K]

/-- A finite sum of local terms, with all infinite places counted with multiplicity. -/
noncomputable def placeSum (F : Finset (FinitePlace K)) :
    (AbsoluteValue K ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ v : InfinitePlace K, v.mult * f v.val) + ∑ v ∈ F, f v.val
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_add, Finset.mul_sum, mul_left_comm]

theorem placeSum_log {x : K} (hx : x ≠ 0) {F : Finset (FinitePlace K)}
    (hF : ∀ v : FinitePlace K, v ∉ F → v x = 1) :
    placeSum F (fun v ↦ log (v x)) = 0 := by
  have hp := congrArg log (prod_abs_eq_one hx)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := F) (fun v hv ↦
    by_contra fun h ↦ hv (hF v h)), log_mul, log_prod, log_prod, log_one] at hp
  · simp only [log_pow] at hp
    exact hp
  · exact fun v _ ↦ (FinitePlace.pos_iff.mpr hx).ne'
  · exact fun v _ ↦ (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne'
  · exact (Finset.prod_pos fun v _ ↦ pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne'
  · exact (Finset.prod_pos fun v _ ↦ FinitePlace.pos_iff.mpr hx).ne'

theorem placeSum_height {x : K} {F : Finset (FinitePlace K)}
    (hF : ∀ v : FinitePlace K, v ∉ F → v x = 1) :
    placeSum F (fun v ↦ log (max (v x) 1)) = Height.logHeight₁ x := by
  have hpos (v : AbsoluteValue K ℝ) : log⁺ (v x) = log (max (v x) 1) := by
    rw [posLog_eq_log_max_one (v.nonneg _), max_comm]
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset _ (s := F)]
  · simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply, hpos]
    rfl
  · intro v hv
    by_contra h
    exact hv (by simp [hF v h])

theorem zagier_infinite {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : x + y = 1)
    (he : 1 - x*y ≠ 0) (v : InfinitePlace K) :
    (2 + φ) * log φ ≤ (4 + 2*φ) * (log (max (v x) 1) + log (max (v y) 1))
      - 2 * log (v (x*y)) - φ * log (v (1-x*y)) := by
  have ha : 0 < v (x*y) := InfinitePlace.pos_iff.mpr (mul_ne_zero hx hy)
  have hb : 0 < v (1-x*y) := InfinitePlace.pos_iff.mpr he
  have hM : 0 < max (v x) 1 := lt_max_of_lt_right zero_lt_one
  have hN : 0 < max (v y) 1 := lt_max_of_lt_right zero_lt_one
  have ht := unitTriangle_bound (x := v.embedding x) (y := v.embedding y)
    (by rw [← map_add, h, map_one])
  rw [← map_mul, ← map_one v.embedding, ← map_sub] at ht
  simp only [InfinitePlace.norm_embedding_eq] at ht
  have hbnd := zagier_arch_bound ha hb (mul_pos hM hN) ht
  rw [log_mul hM.ne' hN.ne'] at hbnd
  linarith only [hbnd]

theorem zagier_finite {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : 1 - x*y ≠ 0) (v : FinitePlace K) :
    0 ≤ (4 + 2*φ) * (log (max (v x) 1) + log (max (v y) 1))
      - 2 * log (v (x*y)) - φ * log (v (1-x*y)) := by
  have ha : 0 < v (x*y) := FinitePlace.pos_iff.mpr (mul_ne_zero hx hy)
  have hb : 0 < v (1-x*y) := FinitePlace.pos_iff.mpr he
  let M := max (v x) 1 * max (v y) 1
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_right ..) (le_max_right ..)
  have ha' : v (x*y) ≤ M := by
    rw [map_mul]
    exact mul_le_mul (le_max_left ..) (le_max_left ..)
      (v.val.nonneg _) (zero_le_one.trans (le_max_right ..))
  have hb' : v (1-x*y) ≤ M := by
    rw [sub_eq_add_neg]
    apply (v.add_le _ _).trans
    rw [map_one, show v (-(x*y)) = v (x*y) from v.val.map_neg _]
    exact max_le hM ha'
  have hn := log_nonneg hM
  have hs := log_mul (lt_max_of_lt_right (b := v x) zero_lt_one).ne'
    (lt_max_of_lt_right (b := v y) zero_lt_one).ne'
  rw [← hs]
  linarith only [log_le_log ha ha', mul_le_mul_of_nonneg_left (log_le_log hb hb')
    goldenRatio_pos.le, mul_nonneg goldenRatio_pos.le hn, hn]

theorem placeSum_lower {F : Finset (FinitePlace K)} {f : AbsoluteValue K ℝ → ℝ}
    {c : ℝ} (hi : ∀ v : InfinitePlace K, c ≤ f v.val)
    (hf : ∀ v : FinitePlace K, 0 ≤ f v.val) :
    (Module.finrank ℚ K : ℝ) * c ≤ placeSum F f := by
  change _ ≤ (∑ v : InfinitePlace K, v.mult * f v.val) + ∑ v ∈ F, f v.val
  rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact le_add_of_le_of_nonneg
    (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hi v) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun v _ ↦ hf v)

theorem zagier_weighted {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : x + y = 1)
    (he : 1 - x*y ≠ 0) :
    (Module.finrank ℚ K : ℝ) * ((2 + φ) * log φ) ≤
      (4 + 2*φ) * (Height.logHeight₁ x + Height.logHeight₁ y) := by
  classical
  have support (z : K) (hz : z ≠ 0) : {v : FinitePlace K | v z ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport hz
  have hs := ((support x hx).union (support y hy)).union (support _ he)
  let F := hs.toFinset
  have hF (v : FinitePlace K) (hv : v ∉ F) : v x = 1 ∧ v y = 1 ∧ v (1-x*y) = 1 := by
    simpa [F, hs.mem_toFinset, and_assoc] using hv
  let f : AbsoluteValue K ℝ → ℝ :=
    (4 + 2*φ) • ((fun v ↦ log (max (v x) 1)) + (fun v ↦ log (max (v y) 1)))
      - (2 : ℝ) • (fun v ↦ log (v (x*y))) - φ • (fun v ↦ log (v (1-x*y)))
  have hp : (Module.finrank ℚ K : ℝ) * ((2 + φ) * log φ) ≤ placeSum F f :=
    placeSum_lower (zagier_infinite hx hy h he) (zagier_finite hx hy he)
  have hxy : ∀ v : FinitePlace K, v ∉ F → v (x*y) = 1 := by
    intro v hv
    rw [map_mul, (hF v hv).1, (hF v hv).2.1, mul_one]
  dsimp only [f] at hp
  rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_add,
    placeSum_height (x := x) (fun v hv ↦ (hF v hv).1),
    placeSum_height (x := y) (fun v hv ↦ (hF v hv).2.1),
    placeSum_log (mul_ne_zero hx hy) hxy, placeSum_log he (fun v hv ↦ (hF v hv).2.2),
    smul_zero, smul_zero, sub_zero, sub_zero] at hp
  exact hp

/-- The absolute logarithmic height relative to a common field of definition. -/
noncomputable def weilLog (x : K) : ℝ := Height.logHeight₁ x / Module.finrank ℚ K

theorem weilLog_nonneg (x : K) : 0 ≤ weilLog x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem weilLog_pow (x : K) (n : ℕ) : weilLog (x ^ n) = n * weilLog x := by
  rw [weilLog, weilLog, Height.logHeight₁_pow, mul_div_assoc]

/-- Zagier's sharp lower bound for the line. -/
theorem zagier_line {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : x + y = 1)
    (he : x*y ≠ 1) : log φ / 2 ≤ weilLog x + weilLog y := by
  have hp := zagier_weighted hx hy h (sub_ne_zero.mpr he.symm)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast (totalWeight_eq_finrank K) ▸ totalWeight_pos K
  rw [weilLog, weilLog, ← add_div, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (show 0 < 4 + 2 * φ by have := goldenRatio_pos; positivity)
  linarith only [hp]

/-- A uniform positive gap off the exceptional set for every positive pair of powers. -/
theorem zagier_diagonal {x y : K} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ n + y ^ m = 1)
    (he : x ^ n * y ^ m ≠ 1) :
    0 < log φ / 2 / (max n m : ℕ) ∧
      log φ / 2 / (max n m : ℕ) ≤ weilLog x + weilLog y := by
  have hn' : (0 : ℝ) < (max n m : ℕ) := by exact_mod_cast (lt_min hn hm).trans_le (min_le_max : min n m ≤ max n m)
  have ht := zagier_line (pow_ne_zero n hx) (pow_ne_zero m hy) h he
  rw [weilLog_pow, weilLog_pow] at ht
  refine ⟨div_pos (half_pos (log_pos one_lt_goldenRatio)) hn', (div_le_iff₀ hn').mpr ?_⟩
  rw [mul_comm, mul_add]
  exact ht.trans (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (weilLog_nonneg x))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (weilLog_nonneg y)))

#print axioms placeSum_log
#print axioms placeSum_height
#print axioms zagier_infinite
#print axioms zagier_finite
#print axioms placeSum_lower
#print axioms zagier_weighted
#print axioms weilLog_nonneg
#print axioms weilLog_pow
#print axioms zagier_line
#print axioms zagier_diagonal

end EffectiveMordellLangAndChabauty
