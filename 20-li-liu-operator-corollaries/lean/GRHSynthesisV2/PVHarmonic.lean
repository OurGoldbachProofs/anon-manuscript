module

/- Smooth numbers and largest-factor extraction adapt GRHSynthesis.Smooth and GRHCanon.HarmonicTwist (Apache-2.0). -/
public import GRHSynthesisV2.PVAbel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.MV
noncomputable section
set_option maxHeartbeats 1000000
open GRHPillars GRHPillars.Ar GRHApplications Finset Real GRHCanon.MV
open scoped Classical
variable {q M N Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

open GRHPillars.Sharp
open GRHSynthesis.MV (log_mass triangle absolute_harmonic)

theorem smooth_harmonic (hy : 44 ≤ log Y) (N : ℕ) :
    (∑ n ∈ N.smoothNumbersUpTo (Y+1), (n:ℝ)⁻¹) ≤ 2 * log Y + 11 := by
  have hY : 1 ≤ Y := by by_contra! h; simp [Nat.eq_zero_of_le_zero (by omega : Y ≤ 0)] at hy; linarith
  let S := N.smoothNumbersUpTo (Y+1)
  let A := ∑ n ∈ S, (n:ℝ)⁻¹
  have hA : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have h : log (↑(Y^2:ℕ)) * A ≤ log (↑(Y^2:ℕ)) + log (↑(Y^2:ℕ))^2 / 2 + (log Y + 4)*A := by
    refine le_trans ?_ (add_le_add (triangle (Y^2) (one_le_pow₀ hY)) (log_mass hY N))
    let T := S.filter fun n => n ≤ Y^2
    have ht : T ⊆ Icc 1 (Y^2) := fun n hn => mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (Nat.mem_smoothNumbersUpTo.mp (mem_filter.mp hn).1).2.1,(mem_filter.mp hn).2⟩
    have hb := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ =>
      (log (↑(Y^2:ℕ)) - log n) * (n:ℝ)⁻¹) ht (fun n h _ =>
        mul_nonneg (sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (mem_Icc.mp h).1)
          (Nat.cast_le.mpr (mem_Icc.mp h).2))) (by positivity))
    refine le_trans ?_ (add_le_add hb le_rfl)
    unfold T A S
    rw [mul_sum,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    split_ifs with h
    · exact le_of_eq (by ring)
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (log_le_log (by positivity) (Nat.cast_le.mpr
        (le_of_not_ge h))) (by positivity)
  rw [Nat.cast_pow, log_pow] at h
  push_cast at h
  change A ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < log Y - 4 by linarith)
  linarith only [h,hy]

omit [NeZero q] in
theorem threshold (near : Bool) (hq : 2 ≤ q) (hl : 5 ≤ log (L q)) :
    ∃ Y : ℕ, 100 ≤ (Y:ℝ) ∧ 44 ≤ log Y ∧
      5000 * L q^3 ≤ divisor near Y ∧
      log Y ≤ (if near then 2 else 4 : ℝ) * (171/20 + 3*log (L q)) := by
  let K := ⌈5000 * L q ^ 3⌉₊
  have hL : 1 ≤ L q := log_scale (by omega)
  have hp : 0 < L q := by linarith
  have hk : 5000 * L q ^3 ≤ (K:ℝ) := Nat.le_ceil _
  have hK : (5000:ℝ) ≤ K :=
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL)).trans hk
  have h0 : 0 < (K:ℝ) := by linarith
  have hlo : 22 ≤ log K := by
    have h := log_le_log (by positivity) (show 2^11 * L q ^3 ≤ (K:ℝ) from
      le_trans (by gcongr; norm_num) hk)
    rw [log_mul (by norm_num) (by positivity), log_pow,log_pow] at h
    push_cast at h
    linarith only [h,hl,log_two_gt_d9]
  have hup : log K ≤ 171/20 + 3*log (L q) := by
    have h : (K:ℝ) < 5000 * L q^3 + 1 := Nat.ceil_lt_add_one (by positivity)
    refine (log_le_log h0 (show (K:ℝ) ≤ 2^12*(11/9) * L q^3 by
      linarith only [h,one_le_pow₀ (n := 3) hL])).trans ?_
    rw [log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by norm_num),log_pow,log_pow]
    push_cast
    linarith only [log_two_lt_d9, log_le_sub_one_of_pos (show (0:ℝ) < 11/9 by norm_num)]
  cases near
  · refine ⟨K^4,?_,?_,?_,?_⟩
    · rw [Nat.cast_pow]; exact le_trans (by norm_num : (100:ℝ) ≤ 5000^4) (by gcongr)
    · rw [Nat.cast_pow,log_pow]; push_cast; linarith
    · simpa only [divisor,Bool.false_eq_true,↓reduceIte,Nat.cast_pow,
        show (K:ℝ)^4=((K:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq h0.le] using hk
    · rw [Nat.cast_pow,log_pow]; norm_num; linarith
  · refine ⟨K^2,?_,?_,?_,?_⟩
    · rw [Nat.cast_pow]; exact le_trans (by norm_num : (100:ℝ) ≤ 5000^2) (by gcongr)
    · rw [Nat.cast_pow,log_pow]; push_cast; linarith
    · simpa only [divisor,↓reduceIte,Nat.cast_pow,Real.sqrt_sq h0.le] using hk
    · rw [Nat.cast_pow,log_pow]; norm_num; linarith

theorem reciprocal (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (near : Bool)
    (hN : N ≤ q) (hx : 100 ≤ (Y:ℝ)) (hl : 44 ≤ log Y)
    (hy : 5000 * L q^3 ≤ divisor near Y) (m : ℕ) (α : ℝ) (hα : near → 2*|α| *N ≤ 1) :
    ‖∑ p ∈ largePrimes N Y m, χ p * phase (p * ((m:ℝ)*α)) / p‖ ≤ cost near / (5000 * L q) := by
  have hL : 0 < L q := zero_lt_one.trans_le (log_scale (NeZero.pos q))
  have hc : 0 ≤ cost near := by unfold cost; split <;> norm_num
  by_cases ht : lower Y m ≤ N/m
  · have hs : Y ≤ lower Y m := le_max_left _ _
    have hx' := hx.trans (Nat.cast_le.mpr hs)
    have hl' : 40 ≤ L (lower Y m) := (by linarith : 40 ≤ log Y).trans
      (log_le_log (by linarith) (by linarith [show (Y:ℝ) ≤ lower Y m from Nat.cast_le.mpr hs] : (Y:ℝ) ≤ 3*↑(lower Y m)))
    have hlarge : largePrimes N Y m = (Ioc (lower Y m) (N/m)).filter Nat.Prime := by
      ext p
      simp only [largePrimes,mem_sdiff,Nat.mem_primesLE,mem_filter,mem_Ioc]
      by_cases hp : p.Prime <;> simp [hp,not_le,and_comm]
    rw [hlarge]
    have hα' : near → 2*|(m:ℝ)*α| * ↑(N/m:ℕ) ≤ 1 := by
      intro h
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have hh : (m:ℝ) * ↑(N/m:ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N m
      linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg α), hα h]
    refine (tail hg hχ near ((Nat.div_le_self N m).trans hN) hx' hl' ht _ hα').trans ?_
    have hd : divisor near Y ≤ divisor near (↑(lower Y m)) := by
      unfold divisor; split <;> gcongr
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hc (by positivity) (hy.trans hd)) (sq_nonneg _)).trans_eq
      (by field_simp)
  · have he : largePrimes N Y m = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      exact hb (Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp ha).1.trans (le_of_not_ge ht),(Nat.mem_primesLE.mp ha).2⟩)
    rw [he,sum_empty,norm_zero]
    positivity


theorem rough_harmonic (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (near : Bool)
    (hN : N ≤ q) (hx : 100 ≤ (Y:ℝ)) (hl : 44 ≤ log Y)
    (hy : 5000 * L q^3 ≤ divisor near Y) (α : ℝ) (hα : near → 2*|α| *N ≤ 1) :
    ‖∑ n ∈ Icc 1 N \ N.smoothNumbersUpTo (Y+1), χ n * phase (n * α) / n‖ ≤ cost near / 5000 := by
  have hL : 0 < L q := zero_lt_one.trans_le (log_scale (NeZero.pos q))
  have hc : 0 ≤ cost near := by unfold cost; split <;> norm_num
  have hh := harmonic_le_one_add_log q
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  have hu : (∑ n ∈ Icc 1 N, (n:ℝ)⁻¹) ≤ L q := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hN)
      (fun n _ _ => by positivity)).trans (hh.trans ?_)
    rw [L,log_mul (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne q))]
    linarith only [log_three_gt_d9]
  rw [← large_factor_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ cost near / (5000 * L q))).trans_eq (by field_simp))
  rw [sum_mul]
  refine sum_le_sum fun m _ => ?_
  have he : (∑ p ∈ largePrimes N Y m, χ (↑(m*p:ℕ)) * phase (↑(m*p:ℕ) * α) / ↑(m*p:ℕ)) =
      χ m / m * ∑ p ∈ largePrimes N Y m, χ p * phase (p * (m * α)) / p := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [Nat.cast_mul, map_mul]
    rw [show (m:ℝ)*p*α = p*(m*α) by ring]
    ring
  rw [he,norm_mul,norm_div,Complex.norm_natCast]
  refine mul_le_mul ?_ (reciprocal hg hχ near hN hx hl hy m α hα) (norm_nonneg _) (by positivity)
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)


theorem harmonic (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ.IsPrimitive)
    (hN : N ≤ q) (near : Bool) (α : ℝ) (hα : near → 2*|α| *N ≤ 1)
    (hl : 5 ≤ log (L q)) :
    ‖harmonicSum χ N α‖ ≤ cost near / 5000 + 11 +
      2 * ((if near then 2 else 4 : ℝ) * (171/20 + 3*log (L q))) := by
  obtain ⟨Y,hx,hy,hK,hu⟩ := threshold near hq hl
  rw [harmonicSum, ← sum_sdiff (smooth_subset N Y)]
  refine (norm_add_le _ _).trans ((add_le_add (rough_harmonic hg hχ near hN hx hy hK α hα)
    ((norm_sum_le _ _).trans ((sum_le_sum ?_).trans (smooth_harmonic hy N)))).trans ?_)
  · intro n _
    rw [norm_div,norm_mul,norm_phase,mul_one,Complex.norm_natCast,div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  · linarith only [hu]

end
end GRHSynthesisV2.MV
