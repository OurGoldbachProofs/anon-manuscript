module

public import EffectiveRothLehmerAndPisot.AbelianHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

lemma abelian_agm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    5 ^ 5 * a ^ 4 * b ≤ 4 ^ 4 * (a + b) ^ 5 := by
  apply sub_nonneg.mp
  rw [show (4:ℝ) ^ 4 * (a + b) ^ 5 - 5 ^ 5 * a ^ 4 * b =
    (a - 4*b)^2 * (256*a^3 + 203*a^2*b + 88*a*b^2 + 16*b^3) by ring]
  positivity

lemma abelian_max_power {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) (n : ℕ) :
    max (v (x ^ n)) 1 * max (v (y ^ n)) 1 = (max (v x) 1 * max (v y) 1) ^ n := by
  rw [mul_pow, max_pow_of_nonneg (v.nonneg _) zero_le_one, max_pow_of_nonneg (v.nonneg _) zero_le_one,
    map_pow, map_pow, one_pow]

lemma abelian_max_bound {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    v x ≤ max (v x) 1 * max (v y) 1 ∧ v y ≤ max (v x) 1 * max (v y) 1 := by
  constructor
  · exact (le_max_left ..).trans (le_mul_of_one_le_right (by positivity) (le_max_right ..))
  · exact (le_max_left ..).trans (le_mul_of_one_le_left (by positivity) (le_max_right ..))

lemma abelian_parallelogram (v : InfinitePlace K) (x y : K) :
    v (x ^ 2 - y ^ 2) ^ 2 + v (x ^ 2 + y ^ 2) ^ 2 ≤
      4 * (max (v x) 1 * max (v y) 1) ^ 4 := by
  obtain ⟨hx,hy⟩ := abelian_max_bound v.val x y
  rw [add_comm, ← v.norm_embedding_eq, ← v.norm_embedding_eq (x ^ 2 - y ^ 2),
    map_add, map_sub, parallelogram_law_with_norm ℂ,
    v.norm_embedding_eq, v.norm_embedding_eq, map_pow, map_pow, ← pow_mul, ← pow_mul]
  have ha := pow_le_pow_left₀ (v.val.nonneg _) hx 4
  have hb := pow_le_pow_left₀ (v.val.nonneg _) hy 4
  change 2 * (v.val x ^ 4 + v.val y ^ 4) ≤ 4 * (max (v.val x) 1 * max (v.val y) 1) ^ 4
  linarith only [ha, hb]

noncomputable def abelianAux (x y : K) : K :=
  (x ^ 2 - y ^ 2) ^ 8 * (x ^ 2 + y ^ 2) ^ 2 / 2 ^ 18

lemma abelian_arch_bound (v : InfinitePlace K) (x y : K) :
    5 ^ 5 * v (abelianAux x y) ≤ max (v (x ^ 20)) 1 * max (v (y ^ 20)) 1 := by
  have hh : v 2 = 2 := by simpa using v.map_natCast 2
  have h := abelian_parallelogram v x y
  have hi := (abelian_agm _ _ (sq_nonneg _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) h 5)
      (by norm_num))
  rw [abelianAux, map_div₀, map_mul, map_pow, map_pow, map_pow, hh]
  change _ ≤ max (v.val _) 1 * max (v.val _) 1
  rw [abelian_max_power]
  simp only [InfinitePlace.coe_apply] at hi ⊢
  linarith only [hi]

lemma abelian_finite_difference (v : FinitePlace K) (x y : K)
    (hx : v (x - y) ≤ v 2 * (max (v x) 1 * max (v y) 1)) :
    v (x ^ 2 - y ^ 2) ≤ v 2 ^ 2 * (max (v x) 1 * max (v y) 1) ^ 2 ∧
    v (x ^ 2 + y ^ 2) ≤ v 2 * (max (v x) 1 * max (v y) 1) ^ 2 := by
  have h2 : v 2 ≤ 1 := by
    simpa [one_add_one_eq_two] using (v.add_le 1 1)
  have hy := (abelian_max_bound v.val x y).2
  have hp : v (x + y) ≤ v 2 * (max (v x) 1 * max (v y) 1) := by
    rw [show x + y = x - y + 2*y by ring]
    apply (v.add_le ..).trans
    rw [map_mul]
    exact max_le hx (mul_le_mul_of_nonneg_left hy (v.val.nonneg _))
  have hm : v (x ^ 2 - y ^ 2) ≤ v 2 ^ 2 * (max (v x) 1 * max (v y) 1) ^ 2 := by
    rw [sq_sub_sq, map_mul, ← mul_pow, sq (v 2 * _)]
    exact mul_le_mul hp hx (v.val.nonneg _) ((v.val.nonneg _).trans hp)
  refine ⟨hm, ?_⟩
  rw [show x ^ 2 + y ^ 2 = x ^ 2 - y ^ 2 + 2 * y ^ 2 by ring]
  apply (v.add_le ..).trans
  rw [map_mul, map_pow]
  exact max_le (hm.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one (v.val.nonneg _) h2
    (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.val.nonneg _) hy 2) (v.val.nonneg _))

lemma abelian_finite_bound (v : FinitePlace K) (x y : K)
    (hx : v (x - y) ≤ v 2 * (max (v x) 1 * max (v y) 1)) :
    v (abelianAux x y) ≤ max (v (x ^ 20)) 1 * max (v (y ^ 20)) 1 := by
  obtain ⟨ha,hb⟩ := abelian_finite_difference v x y hx
  rw [abelianAux, map_div₀, map_mul, map_pow, map_pow, map_pow,
      div_le_iff₀ (pow_pos (v.pos_iff.mpr (by norm_num)) _)]
  simp only [FinitePlace.coe_apply] at ha hb ⊢
  rw [abelian_max_power]
  refine (mul_le_mul (pow_le_pow_left₀ (v.val.nonneg _) ha 8)
    (pow_le_pow_left₀ (v.val.nonneg _) hb 2) (sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem abelian_unramified (x y : K) (hd : x ^ 4 ≠ y ^ 4)
    (hv : ∀ v : FinitePlace K, v (x - y) ≤ v 2 * (max (v x) 1 * max (v y) 1)) :
    (Module.finrank ℚ K : ℝ) * Real.log 5 ≤ 4 * (logHeight₁ x + logHeight₁ y) := by
  have hz : abelianAux x y ≠ 0 := by
    have hh : (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) ≠ 0 := by
      rw [show (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) = x ^ 4 - y ^ 4 by ring]
      exact sub_ne_zero.mpr hd
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hh))
      (pow_ne_zero _ (right_ne_zero_of_mul hh))) (by norm_num)
  have hl := abelian_product_bound (by norm_num : (0:ℝ) < 5 ^ 5) hz
    (fun v => abelian_arch_bound v x y) (fun v => abelian_finite_bound v x y (hv v))
  rw [Real.log_pow, logHeight₁_pow, logHeight₁_pow] at hl
  norm_num at hl
  linarith only [hl]

theorem abelian_ramified (x y : K) (hd : x ^ 2 ≠ y ^ 2)
    (hv : ∀ v : FinitePlace K, v (x - y) ≤ v 2 * (max (v x) 1 * max (v y) 1)) :
    (Module.finrank ℚ K : ℝ) * Real.log 2 ≤ 2 * (logHeight₁ x + logHeight₁ y) := by
  have hz : (x ^ 2 - y ^ 2) / 2 ^ 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hd) (by norm_num)
  have hl : (Module.finrank ℚ K : ℝ) * Real.log 2 ≤ logHeight₁ (x ^ 2) + logHeight₁ (y ^ 2) := by
    refine abelian_product_bound (by norm_num) hz ?_ ?_
    · intro v
      have hh : v 2 = 2 := by simpa using v.map_natCast 2
      rw [map_div₀, map_pow, hh]
      have ht : v (x ^ 2 - y ^ 2) ≤ v (x ^ 2) + v (y ^ 2) := by
        rw [← v.norm_embedding_eq, ← v.norm_embedding_eq (x^2), ← v.norm_embedding_eq (y^2), map_sub]
        exact norm_sub_le .. 
      obtain ⟨ha,hb⟩ := abelian_max_bound v.val (x ^ 2) (y ^ 2)
      simp only [InfinitePlace.coe_apply] at ht ⊢
      linarith only [ht, ha, hb]
    · intro v
      rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (v.pos_iff.mpr (by norm_num)) _), mul_comm]
      simp only [FinitePlace.coe_apply]
      rw [abelian_max_power]
      exact (abelian_finite_difference v x y (hv v)).1
  rw [logHeight₁_pow, logHeight₁_pow] at hl
  norm_num at hl
  linarith only [hl]

#print axioms abelian_agm
#print axioms abelian_max_power
#print axioms abelian_max_bound
#print axioms abelian_parallelogram
#print axioms abelian_arch_bound
#print axioms abelian_finite_difference
#print axioms abelian_finite_bound
#print axioms abelian_unramified
#print axioms abelian_ramified

end EffectiveRothLehmerAndPisot

